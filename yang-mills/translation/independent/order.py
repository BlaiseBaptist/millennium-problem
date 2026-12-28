# order.py TC_RS   changes only the ORDER in which nanoda tries the parts of an equality of applications:
# function head first, then arguments from first to last. The conditions for "equal" stay the same.
import sys
p = sys.argv[1]; s = open(p).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, a; s = s.replace(a, b)
sub("""                            && l_args.iter().copied().zip(r_args.iter().copied()).rev().all(|(x, y)| self.def_eq(x, y))
                            && self.ctx.eq_antisymm_many(l_levels, r_levels) =>""",
"""                            && self.ctx.eq_antisymm_many(l_levels, r_levels)
                            && l_args.iter().copied().zip(r_args.iter().copied()).all(|(x, y)| self.def_eq(x, y)) =>""")
sub("""        let args_eq = args1.into_iter().zip(args2).all(|(xx, yy)| self.def_eq(xx, yy));

        if !args_eq {
            return false
        }

        if !self.def_eq(f1, f2) {
            return false
        }
        true
""", """        if !self.def_eq(f1, f2) {
            return false
        }
        args1.into_iter().zip(args2).all(|(xx, yy)| self.def_eq(xx, yy))
""")
open(p, "w").write(s)
