#!/bin/bash
# Status of the n5check run on all 7 hosts from the box (no tailscale binary; ~/.ssh/config uses *.taile2db2.ts.net,
# g700 and spark via ProxyJump cyber1 with their 100.x HostName). Windows hosts run the command in WSL.
for h in cyber1 aegis g700 rainbow proart spark; do
  case $h in cyber1) d=/mnt/c/sd/grok/n5_rfar_work/n5check_run;; rainbow) d=/root/n5_rfar_work/n5check_run;;
             proart) d=/home/rschl/n5_rfar_work/n5check_run;; *) d=/home/roger/n5_rfar_work/n5check_run;; esac
  c="cd $d && echo N5 $h \$(python3 run_n5check.py status) DRV \$(pgrep -fc 'run_n5check.py run') LOAD \$(cut -d' ' -f1 /proc/loadavg)"
  if [ $h = spark ]; then echo "$c" | timeout 90 ssh -o BatchMode=yes $h bash -s 2>&1 | grep '^N5 ' || echo "N5 $h UNREACHABLE"
  else echo "$c" | timeout 90 ssh -o BatchMode=yes $h "wsl -e bash -s" 2>&1 | grep '^N5 ' || echo "N5 $h UNREACHABLE"; fi
done
cd /workspace/n5_lean_far/runs/box_run && echo "N5 box $(python3 run_n5check.py status --certs /workspace/n5_rfar/work_top/out) DRV $(pgrep -fc 'run_n5check.py run') REGEN $(pgrep -fc 'regen2\?.py')"
