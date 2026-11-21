#!/bin/bash
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# startw.sh WDIR : start hostworker.py in the foreground (launched detached via WMI on Windows hosts)
cd $1 && exec python3 hostworker.py $1 >> worker.out 2>&1
