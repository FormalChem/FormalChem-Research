"""Direct total-density joint optimization independent of posterior labels."""
import json
import resource

from direct import Mixture
from kernels import HERE, Mellin
from run import dump
from variation import PS


def evaluate(data):
    f = Mellin()
    for name, row in data['results'].items():
        if 'direct_M1' not in row:
            continue
        if name == 'adversarial_overlap':
            m = Mixture(2, data['search']['overlap']['selected'][0])
        elif name == 'adversarial_cloud':
            m = Mixture(4, 1., data['search']['cloud']['selected'])
        else:
            count, d = name.split('_')[1:]
            m = Mixture(int(count), float(d[1:]))
        if 'direct_joint' not in row:
            row['direct_joint'] = m.fit_mobile(f)
        fit = m.fit_mobile(f, power=18, expanded=True)
        row['expanded_joint'] = fit
        row.setdefault('before_direct_joint', row['screen_score'])
        row['screen_score'] = min(row['before_direct_joint'], row['direct_joint']['mean'], fit['mean'])
        row['screen_minus_PS'] = row['screen_score']-PS
        print('expanded_joint', name, 'holdout', fit['mean'], 'spread', fit['spread'],
              'train tangent gap', fit['training_box_gap'], 'status', fit['status'], flush=True)
    data['dictionary']['direct_joint'] = (
        'M1 and M2 positive mixture on total density. Five price bins of a/max(component a); '
        'mu=a*(alpha+delta). Independent scrambled Sobol validation using equal mixture '
        'of M1 u h and Gamma(2,1) radial laws. No contact reduction, no label Jensen. '
        'Tangent gap pertains to the training sample only.')
    scores = {k:r['screen_score'] for k,r in data['results'].items()}
    data['screen_worst'] = max(scores, key=scores.get)
    data['screen_max'] = max(scores.values())
    data['screen_max_minus_PS'] = data['screen_max']-PS
    data['screen_above_PS'] = [k for k,v in scores.items() if v>PS]
    data['peak_rss_kib'] = max(data['peak_rss_kib'], resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print('Gate A2-2', data['classification'], 'above', data['screen_above_PS'],
          'max', data['screen_worst'], data['screen_max'], 'minus PS', data['screen_max_minus_PS'])
    dump(HERE/'summary.json', data)


if __name__ == '__main__':
    evaluate(json.loads((HERE/'summary.json').read_text()))
