
mtype = { idle, req, ack, error };
mtype state = idle;

active proctype RequestResponse()
{
    do
    :: atomic {
        (state == idle);
        state = req
    }

    :: atomic {
        (state == req);
        if
        :: state = req
        :: state = ack
        fi
    }

    :: atomic {
        (state == ack);
        state = idle
    }
    od
}

ltl p_no_error {
    [] (state != error)
}

ltl p_ack_next_idle {
    [] ((state == ack) -> X (state == idle))
}

ltl p_idle_next_req {
    [] ((state == idle) -> X (state == req))
}

ltl p_request_eventually_ack {
    [] ((state == req) -> <> (state == ack))
}
