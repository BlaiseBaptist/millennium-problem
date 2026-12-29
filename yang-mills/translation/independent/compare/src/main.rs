//! compare NAME A.ndjson [B.ndjson]
//! Reads lean4export files (format 3.1.0) without Lean. Prints the kinds of declarations, the axioms and
//! the number of constants behind NAME. With B: compares the statement of NAME and, in full, every
//! constant the statement depends on. Expressions are compared by a SHA-256 hash of their whole tree,
//! including binder names.
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{BufRead, BufReader};

type H = [u8; 32];
struct Decl { kind: &'static str, hash: H, ty: u32, exprs: Vec<u32>, group: Vec<u32> }
struct File {
    names: Vec<String>, exprs: Vec<H>,
    /// children of each expression, and the constant it names (0 = none)
    kids: Vec<[u32; 3]>, cst: Vec<u32>, decls: HashMap<u32, Decl>,
    nat: usize, string: usize, lines: usize,
}

fn h(parts: &[&[u8]]) -> H {
    let mut d = Sha256::new();
    for p in parts { d.update((p.len() as u64).to_le_bytes()); d.update(p); }
    d.finalize().into()
}
fn u(v: &Value) -> u32 { v.as_u64().expect("number") as u32 }

fn read(path: &str) -> File {
    let mut f = File { names: vec![String::new()], exprs: vec![], kids: vec![], cst: vec![], decls: HashMap::new(), nat: 0, string: 0, lines: 0 };
    let mut nh: Vec<H> = vec![h(&[b"anon"])];
    let mut lh: Vec<H> = vec![h(&[b"zero"])];
    let mut r = BufReader::with_capacity(1 << 20, std::fs::File::open(path).expect("open"));
    let mut line = String::new();
    loop {
        line.clear();
        if r.read_line(&mut line).expect("read") == 0 { break }
        f.lines += 1;
        let v: Value = serde_json::from_str(&line).expect("json");
        let o = v.as_object().expect("object");
        if let Some(i) = o.get("in") {
            assert_eq!(u(i) as usize, nh.len());
            let (p, s, tag) = if let Some(x) = o.get("str") { (u(&x["pre"]), x["str"].as_str().unwrap().to_string(), "s") }
                else { let x = &o["num"]; (u(&x["pre"]), x["i"].to_string(), "n") };
            nh.push(h(&[tag.as_bytes(), &nh[p as usize], s.as_bytes()]));
            let pre = &f.names[p as usize];
            let full = if pre.is_empty() { s } else { format!("{pre}.{s}") };
            f.names.push(full);
        } else if let Some(i) = o.get("il") {
            assert_eq!(u(i) as usize, lh.len());
            let two = |x: &Value| (lh[u(&x[0]) as usize], lh[u(&x[1]) as usize]);
            let n = if let Some(x) = o.get("succ") { h(&[b"succ", &lh[u(x) as usize]]) }
                else if let Some(x) = o.get("max") { let (a, b) = two(x); h(&[b"max", &a, &b]) }
                else if let Some(x) = o.get("imax") { let (a, b) = two(x); h(&[b"imax", &a, &b]) }
                else { h(&[b"param", &nh[u(&o["param"]) as usize]]) };
            lh.push(n);
        } else if let Some(i) = o.get("ie") {
            assert_eq!(u(i) as usize, f.exprs.len());
            let e = |x: &Value| f.exprs[u(x) as usize];
            let n = |x: &Value| nh[u(x) as usize];
            const NO: u32 = u32::MAX;
            let (hash, kids, c) = if let Some(x) = o.get("app") {
                (h(&[b"app", &e(&x["fn"]), &e(&x["arg"])]), [u(&x["fn"]), u(&x["arg"]), NO], 0)
            } else if let Some(x) = o.get("const") {
                let mut b = vec![]; for l in x["us"].as_array().unwrap() { b.extend(lh[u(l) as usize]) }
                (h(&[b"const", &n(&x["name"]), &b]), [NO; 3], u(&x["name"]))
            } else if let Some(x) = o.get("lam") {
                (h(&[b"lam", &n(&x["name"]), &e(&x["type"]), &e(&x["body"]), x["binderInfo"].as_str().unwrap().as_bytes()]), [u(&x["type"]), u(&x["body"]), NO], 0)
            } else if let Some(x) = o.get("forallE") {
                (h(&[b"pi", &n(&x["name"]), &e(&x["type"]), &e(&x["body"]), x["binderInfo"].as_str().unwrap().as_bytes()]), [u(&x["type"]), u(&x["body"]), NO], 0)
            } else if let Some(x) = o.get("letE") {
                (h(&[b"let", &n(&x["name"]), &e(&x["type"]), &e(&x["value"]), &e(&x["body"])]), [u(&x["type"]), u(&x["value"]), u(&x["body"])], 0)
            } else if let Some(x) = o.get("proj") {
                (h(&[b"proj", &n(&x["typeName"]), x["idx"].to_string().as_bytes(), &e(&x["struct"])]), [u(&x["struct"]), NO, NO], u(&x["typeName"]))
            } else if let Some(x) = o.get("bvar") { (h(&[b"bvar", x.to_string().as_bytes()]), [NO; 3], 0)
            } else if let Some(x) = o.get("sort") { (h(&[b"sort", &lh[u(x) as usize]]), [NO; 3], 0)
            } else if let Some(x) = o.get("natVal") { f.nat += 1; (h(&[b"nat", x.as_str().unwrap().as_bytes()]), [NO; 3], 0)
            } else if let Some(x) = o.get("strVal") { f.string += 1; (h(&[b"strlit", x.as_str().unwrap().as_bytes()]), [NO; 3], 0)
            } else { panic!("unknown expression: {line}") };
            f.exprs.push(hash); f.kids.push(kids); f.cst.push(c);
        } else if o.contains_key("meta") { println!("{path}: {}", line.trim());
        } else {
            // a declaration: hash every field, with name and expression indices replaced by their hashes
            let (key, body) = o.iter().next().unwrap();
            assert_eq!(o.len(), 1);
            fn walk(k: &str, v: &Value, nh: &[H], eh: &[H], out: &mut Vec<u8>, es: &mut Vec<u32>) {
                out.extend(k.as_bytes()); out.push(0);
                match (k, v) {
                    ("type" | "value" | "rhs", Value::Number(_)) => { es.push(u(v)); out.extend(eh[u(v) as usize]) }
                    ("name" | "induct" | "ctor", Value::Number(_)) => out.extend(nh[u(v) as usize]),
                    ("levelParams" | "all" | "ctors", Value::Array(a)) if a.iter().all(|x| x.is_number()) => { out.extend((a.len() as u64).to_le_bytes()); for x in a { out.extend(nh[u(x) as usize]) } }
                    (_, Value::Object(m)) => { let mut ks: Vec<_> = m.keys().collect(); ks.sort(); for k in ks { walk(k, &m[k], nh, eh, out, es) } }
                    (_, Value::Array(a)) => { out.extend((a.len() as u64).to_le_bytes()); for x in a { walk("", x, nh, eh, out, es) } }
                    _ => { out.extend(v.to_string().as_bytes()); out.push(0) }
                }
            }
            let (mut b, mut es) = (vec![], vec![]);
            walk(key, body, &nh, &f.exprs, &mut b, &mut es);
            let hash = h(&[&b]);
            let mut add = |x: &Value, kind, group: Vec<u32>, es: Vec<u32>| {
                let old = f.decls.insert(u(&x["name"]), Decl { kind, hash, ty: u(&x["type"]), exprs: es, group });
                assert!(old.is_none(), "declared twice");
            };
            match key.as_str() {
                "axiom" => add(body, "axiom", vec![], es), "def" => add(body, "def", vec![], es), "opaque" => add(body, "opaque", vec![], es),
                "thm" => add(body, "thm", vec![], es), "quot" => add(body, "quot", vec![], es),
                "inductive" => {
                    let all: Vec<(&Value, &'static str)> = [("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")].iter()
                        .flat_map(|(k, n)| body[*k].as_array().unwrap().iter().map(move |x| (x, *n))).collect();
                    let group: Vec<u32> = all.iter().map(|x| u(&x.0["name"])).collect();
                    for (x, n) in all { add(x, n, group.clone(), es.clone()) }
                }
                k => panic!("unknown declaration {k}"),
            }
        }
    }
    f
}

/// all constants reachable from these expressions
fn behind(f: &File, start: &[u32]) -> HashSet<u32> {
    let (mut seen, mut done) = (vec![false; f.exprs.len()], HashSet::new());
    let mut todo = start.to_vec();
    while let Some(e) = todo.pop() {
        if e == u32::MAX || std::mem::replace(&mut seen[e as usize], true) { continue }
        todo.extend(f.kids[e as usize]);
        let mut cs = vec![f.cst[e as usize]];
        while let Some(c) = cs.pop() {
            if c == 0 || !done.insert(c) { continue }
            let d = f.decls.get(&c).unwrap_or_else(|| panic!("constant {} is used but not in the file", f.names[c as usize]));
            todo.extend(&d.exprs); cs.extend(&d.group);
        }
    }
    done
}

fn find(f: &File, name: &str) -> u32 {
    let v: Vec<u32> = f.decls.keys().copied().filter(|n| f.names[*n as usize] == name).collect();
    assert_eq!(v.len(), 1, "{name}: expected exactly one declaration"); v[0]
}

fn hex(x: &H) -> String { x.iter().map(|b| format!("{b:02x}")).collect() }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut seen: Vec<(H, BTreeMap<String, H>)> = vec![];
    for p in &a[2..] {
        let f = read(p);
        let mut kinds: BTreeMap<&str, usize> = BTreeMap::new();
        for d in f.decls.values() { *kinds.entry(d.kind).or_default() += 1 }
        println!("{p}: {} lines, {} expressions, {} natural and {} string literals", f.lines, f.exprs.len(), f.nat, f.string);
        println!("{p}: {} declarations {kinds:?}", f.decls.len());
        let mut ax: Vec<&str> = f.decls.iter().filter(|(_, d)| d.kind == "axiom").map(|(n, _)| f.names[*n as usize].as_str()).collect();
        ax.sort(); println!("{p}: AXIOMS {ax:?}");
        let n = find(&f, &a[1]); let d = &f.decls[&n];
        println!("{p}: {} is a {}, statement {}", a[1], d.kind, hex(&f.exprs[d.ty as usize]));
        println!("{p}: constants behind the whole of {}: {}", a[1], behind(&f, &d.exprs).len() + 1);
        let s = behind(&f, &[d.ty]);
        println!("{p}: constants behind its statement: {}", s.len());
        let m: BTreeMap<String, H> = s.iter().map(|c| (f.names[*c as usize].clone(), f.decls[c].hash)).collect();
        assert_eq!(m.len(), s.len(), "two names print alike");
        seen.push((f.exprs[d.ty as usize], m));
    }
    if seen.len() == 2 {
        let (x, y) = (&seen[0], &seen[1]);
        let bad: Vec<_> = x.1.keys().chain(y.1.keys()).filter(|k| x.1.get(*k) != y.1.get(*k)).collect::<HashSet<_>>().into_iter().take(10).collect();
        println!("same statement: {}; differing constants behind it: {bad:?}", x.0 == y.0);
        if x.0 != y.0 || !bad.is_empty() { println!("COMPARE FAILED"); std::process::exit(1) }
        println!("COMPARE OK");
    }
}
