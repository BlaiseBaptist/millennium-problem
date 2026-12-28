//! driver CONFIG THREADS DONE [DEFER]
//! Calls the unmodified `check_declar` of nanoda on every declaration, as nanoda's own binary does, but
//! writes each accepted declaration to DONE (so a stopped run can go on) and reports slow ones.
//! DEFER: comma-separated indices to leave for a later run; the run is then not complete.
use nanoda_lib::util::Config;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::{atomic::{AtomicUsize, Ordering::SeqCst}, Mutex};
use std::time::{Duration, Instant};

fn rss() -> usize {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    s.lines().find(|l| l.starts_with("VmRSS")).unwrap().split_whitespace().nth(1).unwrap().parse::<usize>().unwrap() / 1024
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let threads: usize = a[2].parse().unwrap();
    let defer: HashSet<usize> = a.get(4).map(|s| s.split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect()).unwrap_or_default();
    let cfg = Config::try_from(std::path::Path::new(&a[1])).expect("config");
    let stack = cfg.stack_size_bytes;
    let mut pp = cfg.get_pp_destination().expect("output");
    let (file, skipped) = cfg.to_export_file().expect("export file");
    assert!(skipped.is_empty(), "skipped axioms");
    let n = file.declars.len();
    let name = |i: usize| file.with_ctx(|c| format!("{:?}", c.debug_print(file.declars.get_index(i).unwrap().1.info().name)));
    let mut ok: HashSet<usize> = HashSet::new();
    for l in std::fs::read_to_string(&a[3]).unwrap_or_default().lines() {
        let mut w = l.split(' '); let i: usize = w.next().unwrap().parse().unwrap();
        assert_eq!(w.next().unwrap(), name(i), "DONE belongs to another export"); ok.insert(i);
    }
    println!("parsed {n} declarations, {} already accepted, {} deferred, memory {} MB", ok.len(), defer.len(), rss());
    let done = Mutex::new((std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).expect("done file"), ok));
    let (next, left, bad) = (AtomicUsize::new(0), AtomicUsize::new(threads), Mutex::new(vec![]));
    let busy: Mutex<HashMap<usize, Instant>> = Mutex::new(HashMap::new());
    std::thread::scope(|s| {
        for _ in 0..threads {
            std::thread::Builder::new().stack_size(stack).spawn_scoped(s, || {
                loop {
                    let i = next.fetch_add(1, SeqCst);
                    if i >= n { break }
                    if defer.contains(&i) || done.lock().unwrap().1.contains(&i) { continue }
                    let t = Instant::now();
                    busy.lock().unwrap().insert(i, t);
                    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| file.check_declar(file.declars.get_index(i).unwrap().1)));
                    busy.lock().unwrap().remove(&i);
                    let sec = t.elapsed().as_secs();
                    if r.is_ok() {
                        let mut d = done.lock().unwrap(); writeln!(d.0, "{i} {} {sec}", name(i)).unwrap(); d.1.insert(i);
                    } else { println!("REJECTED {i} {}", name(i)); bad.lock().unwrap().push(i) }
                    if sec >= 10 { println!("slow {i} {} {sec} s, memory {} MB", name(i), rss()) }
                }
                left.fetch_sub(1, SeqCst);
            }).unwrap();
        }
        s.spawn(|| { let mut k = 0; while left.load(SeqCst) > 0 { std::thread::sleep(Duration::from_secs(1)); k += 1; if k % 15 == 0 {
            let b: Vec<String> = busy.lock().unwrap().iter().filter(|x| x.1.elapsed().as_secs() >= 10).map(|(i, t)| format!("{i} {} {} s", name(*i), t.elapsed().as_secs())).collect();
            println!("at {} of {n}, memory {} MB, long: {b:?}", next.load(SeqCst).min(n), rss());
        } } });
    });
    let (d, bad) = (done.into_inner().unwrap().1, bad.into_inner().unwrap());
    let missing = (0..n).filter(|i| !d.contains(i)).count();
    println!("accepted {} of {n}, rejected {}, not checked {}", d.len(), bad.len(), missing - bad.len());
    let e = file.pp_selected_declars(pp.as_mut());
    println!("printer errors: {e:?}");
    if missing == 0 { println!("ALL ACCEPTED") } else { println!("NOT COMPLETE"); std::process::exit(1) }
}
