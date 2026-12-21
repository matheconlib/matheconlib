"""A separate numerical diagnostic. The independent fit never loads this file."""

import numpy as np

d = np.load("results/stock2.npz")
np.savetxt(".local/point.txt", np.r_[d["theta"].ravel(), d["W"].ravel()], fmt="%.17g")
