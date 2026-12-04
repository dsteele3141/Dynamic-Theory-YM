#!/bin/bash
cd ~/sim/glueball
p570=$(pgrep -f "su3_glueball 10 16 5.70" | head -1); p585=$(pgrep -f "su3_glueball 12 16 5.85" | head -1)
( while kill -0 $p570 2>/dev/null; do sleep 60; done; OMP_NUM_THREADS=6 ./su3_mcrg 32 5.70 3 300 150 5 571 0,0.25,0.5 5 > m570_32.txt 2> m570_32.err ) &
( while kill -0 $p585 2>/dev/null; do sleep 60; done; OMP_NUM_THREADS=6 ./su3_mcrg 32 6.00 3 300 150 5 601 0,0.25,0.5 5 > m600_32.txt 2> m600_32.err ) &
wait
