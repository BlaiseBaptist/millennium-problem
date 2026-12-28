#!/bin/bash
# box.sh THREADS command...   the sandbox of ym-build/check/box.sh with our own folders:
# no network, no home; everything read-only except /out (ym-kernel/out)
B=$HOME/agent-work/ym-build; S=$B/src/lean; K=$HOME/agent-work/ym-kernel; N=$1; shift
P=$(cd $B/trusted/.lake/packages && for p in *; do printf ':/work/lean/.lake/packages/%s/.lake/build/lib/lean' "$p"; done)
mkdir -p $K/out $K/bin
exec bwrap --unshare-all --die-with-parent --new-session --cap-drop ALL --clearenv \
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --symlink usr/bin /sbin \
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home \
  --ro-bind $B/tools/elan/toolchains/leanprover--lean4---v4.32.0 /lean \
  --ro-bind $S /work/lean --ro-bind $B/trusted/.lake/packages /work/lean/.lake/packages \
  --ro-bind $K/scripts /scripts --ro-bind $K/bin /tools --bind $K/out /out \
  --chdir /out --setenv HOME /tmp --setenv PATH /lean/bin:/usr/bin --setenv LC_ALL C.UTF-8 \
  --setenv LEAN_NUM_THREADS $N --setenv LEAN_PATH "/work/lean/.lake/build/lib/lean$P:/out/lib" "$@"
