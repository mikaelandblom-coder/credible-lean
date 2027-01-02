"""Credibility from error terms: best premiums, their errors, and what a simpler rule costs. Goes with the book in `book/`.

    from credible import Data, Tariff, Level, Noise

    data = Data(volume=[2, 2.5, 2.5, 3], cost=[145.62, 265.92, 234.63, 213.61])
    model = Tariff(200) + Level(900) + Noise(9000)
    model.fit(data).premium
"""
from .data import Data
from .model import Model
from .rule import Rule, average, own_mean
from .simulate import Gamma, Normal
from .terms import Level, Mean, Noise, Shock, Tariff

__all__ = ["Data", "Gamma", "Level", "Mean", "Model", "Noise", "Normal", "Rule", "Shock", "Tariff", "average", "own_mean"]
