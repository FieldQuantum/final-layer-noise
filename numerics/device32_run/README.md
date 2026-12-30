# Sampling costs on 32-cycle device circuits

The [34 selected conditions](reliable/latest/checked34.csv) and [322-condition window scan](reliable/latest/checked_scan.csv) use full circuit layouts at 31, 67 and 83 qubits and connected subgraphs at 8, 16 and 24. The tables estimate unsliced contraction FLOPs per independent sample. No full-string total variation target was verified for this batch.

[Methods, error diagnostics and reproduction instructions](reliable/) accompany the data. The shared contraction kernel is in [engine.py](engine.py). [replay.py](replay.py) and [test_engine.py](test_engine.py) support optional small-circuit checks.
