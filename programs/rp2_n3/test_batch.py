# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np
from n3lib import *
from n3batch import *
rng=np.random.default_rng(1)
Rs=[np.array([rotvec(rng.normal(size=3)*2) for _ in range(500)]) for _ in range(3)]
mb=packing_margin_batch(Rs)
ms=np.array([packing_margin([Rs[0][k],Rs[1][k],Rs[2][k]]) for k in range(500)])
print(np.abs(mb-ms).max())
