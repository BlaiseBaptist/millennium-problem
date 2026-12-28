#!/bin/bash
# tools.sh   builds the checker, the exporter and the comparison tool from pinned sources.
# Only the crate download has network; every compilation runs without it.
set -euo pipefail
K=$HOME/agent-work/ym-kernel; T=$HOME/agent-work/ym-build/tools/elan/toolchains/leanprover--lean4---v4.32.0
NANODA=7aa17cf6d5aca6a298db935f5a317076db2d1e25; EXPORT=4e7915201d3f9f04470d9eae002fa695f7cdc589
R=$(rustc --print sysroot)   # the real toolchain; /usr/bin/cargo may be a rustup proxy
cd $K; mkdir -p cargo bin compare-build driver-build
[ -d nanoda-src/.git ] || git clone -q https://github.com/ammkrn/nanoda_lib nanoda-src
[ -d export-src/.git ] || git clone -q https://github.com/leanprover/lean4export export-src
git -C nanoda-src checkout -q $NANODA; git -C export-src checkout -q $EXPORT
cp -r scripts/compare/. compare-build/; cp -r scripts/driver/. driver-build/
[ -e driver-build/Cargo.lock ] || cp nanoda-src/Cargo.lock driver-build/   # the same crate versions as nanoda
for d in nanoda-src compare-build driver-build; do CARGO_HOME=$K/cargo nice -19 cargo fetch --manifest-path $K/$d/Cargo.toml $([ -e scripts/${d%-build}/Cargo.lock ] || [ $d = nanoda-src ] && echo --locked); done
sys=(--ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home --clearenv --setenv HOME /tmp --setenv LC_ALL C.UTF-8)
for d in nanoda-src compare-build driver-build; do
  nice -19 bwrap --unshare-all --die-with-parent "${sys[@]}" --bind $K/$d /src --ro-bind $K/nanoda-src /nanoda-src --bind $K/cargo /cargo --ro-bind $R /rust --chdir /src \
    --setenv PATH /rust/bin:/usr/bin --setenv CARGO_HOME /cargo cargo build --release --offline --locked -j 3
done
# the same driver on a copy of nanoda with another comparison order (order.py)
rm -rf order-src; mkdir order-src; cp -r nanoda-src/{Cargo.toml,Cargo.lock,README.md,src} order-src/; python3 -I scripts/order.py order-src/src/tc.rs
nice -19 bwrap --unshare-all --die-with-parent "${sys[@]}" --bind $K/driver-build /src --ro-bind $K/order-src /nanoda-src --bind $K/cargo /cargo --ro-bind $R /rust --chdir /src \
  --setenv PATH /rust/bin:/usr/bin --setenv CARGO_HOME /cargo cargo build --release --offline --locked -j 3 --target-dir /src/target-order
nice -19 bwrap --unshare-all --die-with-parent "${sys[@]}" --ro-bind $T /lean --bind $K/export-src /src --chdir /src \
  --setenv PATH /lean/bin:/usr/bin --setenv LEAN_NUM_THREADS 3 lake build lean4export
cp nanoda-src/target/release/nanoda_bin compare-build/target/release/compare driver-build/target/release/driver export-src/.lake/build/bin/lean4export bin/
cp driver-build/target-order/release/driver bin/driver-order
sha256sum bin/*
