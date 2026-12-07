# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Set the current process to BelowNormal (Windows) or nice +10 (POSIX)."""
import sys

BELOW_NORMAL_PRIORITY_CLASS = 0x00004000


def set_below_normal() -> str:
    if sys.platform == 'win32':
        import ctypes
        k = ctypes.WinDLL('kernel32', use_last_error=True)
        k.GetCurrentProcess.restype = ctypes.c_void_p
        k.SetPriorityClass.argtypes = (ctypes.c_void_p, ctypes.c_uint32)
        k.SetPriorityClass.restype = ctypes.c_int
        h = k.GetCurrentProcess()
        ok = k.SetPriorityClass(h, BELOW_NORMAL_PRIORITY_CLASS)
        if not ok:
            return f'failed err={ctypes.get_last_error()} handle={h}'
        return 'BelowNormal'
    else:
        import os
        os.nice(10)
        return 'nice+10'
