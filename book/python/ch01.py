from credible import Data, Tariff, Level, Noise, own_mean

data = Data(volume=[2, 2.5, 2.5, 3], cost=[145.62, 265.92, 234.63, 213.61])
model = Tariff(200) + Level(900) + Noise(9000)
best = model.fit(data)
best.factor                   # 0.500
best.premium                  # 209.17
best.mse                      # 450

own = own_mean(data)
own.premium                   # 218.34
model.mse(own)                # 900
mix = 0.3 * own + 0.7 * 200
model.mse(mix)                # 522

# kappa taken as 20 instead of 10
wrong = (Tariff(200) + Level(900) + Noise(18000)).fit(data)
wrong.premium                 # 206.11
model.mse(wrong)              # 500
100 * model.loss(wrong)       # 11.11
