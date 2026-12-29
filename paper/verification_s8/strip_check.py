"""Recompute Fig. S9c log-linear slopes and Fig. S10b comparisons from saved summaries."""
from pathlib import Path
import json
import numpy as np
def load(name):
    return json.loads((Path('numerics/results')/name).read_text())
small=load('exp7a_haar_deep_d8.json')
large=load('exp6_haar_192_200q.json')
for data,w in [(small,'6'),(large,'4')]:
    for geometry,s in data.items():
        k=s['k_list']
        y=[s['by_k'][str(j)]['mean'][w] for j in k]
        slope,intercept=np.polyfit(k,np.log(y),1)
        print('S9c',geometry,'w',w,'c',-slope)
m=large['24x8_d6_hi']['mechanism_w3']
for name in ('one_per_2x2','random_in_C','whole_2x2'):
    print('S10b',name,'m=0',m['0'][name],'m=8',m['8'][name],'fractional decrease',1-m['8'][name]['mean']/m['0'][name]['mean'])
