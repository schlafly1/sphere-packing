#!/bin/bash
# startw.sh WDIR : start hostworker.py in the foreground (launched detached via WMI on Windows hosts)
cd $1 && exec python3 hostworker.py $1 >> worker.out 2>&1
