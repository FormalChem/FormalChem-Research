"""Recover each nonzero spectral multiplier and the whole final batch."""
import json
import numpy as np

def main():
    fit=np.load('fine_refined.npz')
    trace=json.loads(str(fit['trace']))
    ids=fit['row_types']
    prices=fit['y'][-len(ids):]
    selected=set(ids[(ids>0)&(prices>0)].tolist())
    selected.update(range(trace[-2]['nray']+1,trace[-1]['nray']+1))
    rays=np.array(sorted(selected),dtype=int)-1
    print('original rays',len(fit['rays']),'positive-price rays',np.count_nonzero((ids>0)&(prices>0)),'union with final batch',len(rays))
    print('retained all limiting omega',len(fit['omegas']))
    np.savez_compressed('fine_priced.npz',rays=fit['rays'][rays],source_ids=rays+1,omegas=fit['omegas'],edges=fit['edges'],trace=json.dumps([{'nray':len(rays)}]))
if __name__=='__main__':main()
