cd /tmp/ym-abel; xargs -P 2 -L 1 sh -c 'nice -19 ./${BIN:-abel3} "$@" > out/$(echo "$@"|tr " =" "_-") 2>&1' _ < $1; echo ok > $1.done
