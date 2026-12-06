# Spin results for `model_spin.pml`

| property | mode | verdict | errors | states | transitions | memory (MB) | time (s) |
|---|---|---|---|---|---|---|---|
| `p_no_error` | plain | **HOLDS** | 0 | 3 | - | 128.730 | 0 |
| `p_ack_next_idle` | plain | **HOLDS** | 0 | 4 | - | 128.730 | 0 |
| `p_idle_next_req` | plain | **HOLDS** | 0 | 4 | - | 128.730 | 0 |
| `p_request_eventually_ack` | plain | **VIOLATED** | 1 | 3 | - | 128.730 | 0 |
| `p_request_eventually_ack` | fair | **VIOLATED** | 1 | 4 | - | 128.730 | 0 |
