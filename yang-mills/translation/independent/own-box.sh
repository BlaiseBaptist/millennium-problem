#!/bin/bash
# own-box.sh THREADS command...   like box.sh, but WITHOUT the published build: it has modules with the same names as ours.
# Our source is /own (read-only), Mathlib and its packages are read-only, only /out is writable. No network, no home.
B=$HOME/agent-work/ym-build; K=$HOME/agent-work/ym-kernel; N=$1; shift
P=$(cd $B/trusted/.lake/packages && for p in *; do printf '/packages/%s/.lake/build/lib/lean:' "$p"; done)
exec bwrap --unshare-all --die-with-parent --new-session --cap-drop ALL --clearenv \
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --symlink usr/bin /sbin \
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home \
  --ro-bind $B/tools/elan/toolchains/leanprover--lean4---v4.32.0 /lean \
  --ro-bind $B/trusted/.lake/packages /packages --ro-bind $K/own-src/yang-mills /own \
  --ro-bind $K/scripts /scripts --ro-bind $K/bin /tools --bind $K/out /out \
  --chdir /out --setenv HOME /tmp --setenv PATH /lean/bin:/usr/bin --setenv LC_ALL C.UTF-8 \
  --setenv LEAN_NUM_THREADS $N --setenv LEAN_PATH "$P/out/own-lib" "$@"
