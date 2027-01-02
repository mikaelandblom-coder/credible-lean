from credible import Data, Mean, Level, Noise, Shock

data = Data(cohort=[1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
            year=[1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4],
            volume=[8, 9, 11, 12, 2, 2.5, 2.5, 3, 0.5, 0.5, 0.5, 1],
            cost=[159.62, 209.22, 170.72, 224.86,
                  117.19, 318.81, 215.76, 217.63,
                  207.51, 254.61, 45.36, 187.68])
classical = Mean() + Level(900) + Noise(9000)
model = classical + Shock(400)

rates = classical.fit(data)     # the shock is ignored
rates.premium                # 194.9 211.6 196.0
rates.mse                    # 204 600 1104
model.mse(rates)             # 306.5 702.3 1207.9
best = model.fit(data)
best.premium                 # 194.2 210.5 194.8
best.mse                     # 305.6 701.5 1206.4
100 * model.loss(rates)      # 0.30 0.12 0.12
