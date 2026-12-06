| property | mode | verdict | errors | states | transitions | memory (MB) | time (s) |
|---|---|---|---|---|---|---|---|
| `safety_no_error` | plain | **HOLDS** | 0 | 3 | - | 128.730 | 0 |
| `safety_ack_returns_idle` | plain | **HOLDS** | 0 | 4 | - | 128.730 | 0 |
| `safety_idle_to_req` | plain | **HOLDS** | 0 | 4 | - | 128.730 | 0 |
| `liveness_request_gets_ack` | plain | **VIOLATED** | 1 | 3 | - | 128.730 | 0 |
| `liveness_request_gets_ack` | fair | **VIOLATED** | 1 | 4 | - | 128.730 | 0 |
