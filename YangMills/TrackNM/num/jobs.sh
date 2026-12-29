#!/bin/bash
# production job lists: jobs/prod (nm) and jobs/b3 (gf)
mkdir -p jobs; { for r in 1 2 3 4 5 6 7 8; do for k in 2.25 2.75; do echo "S s5_$k 4 8 8000 1 10$r"; [ $r -le 3 ] && echo "S s5_$k 4 8 2000 4 20$r"; done
 [ $r -le 4 ] && for k in 2.75 4.5; do echo "G s5_$k 24 24 5$r"; done; [ $r -le 2 ] && for k in 2.75 4.5; do echo "G s5_$k 20 40 5$r"; done; done
echo "G u5_2.75 24 30 51"; echo "G u5_2.75n 12 80 51"
for w in s5_2.25n s5_2.75n s5_2n s5_1.75n; do for r in 1 2; do echo "S $w 4 4 3200 10 10$r"; done; done
for w in s5_2.75n s5_4.5n; do for r in 1 2; do echo "G $w 12 250 5$r"; done; done; echo "S u5_4.5n 4 4 6400 4 101"; } > jobs/prod
{ for r in 1 2 3 4 5 6; do echo "3 8 19 36 5 5$r"; done; for r in 1 2 3; do echo "3 8 20 12 60 5$r"; done; } > jobs/b3
grep ^G jobs/prod > jobs/ext; for r in 1 2 3 4 5 6 7 8; do for k in 2.75 2.25; do echo "S s5_$k 4 8 16000 1 30$r"; done; done >> jobs/ext # repeat of the flow runs with a stable step, and the extension of Test A
