# Proof: binary exponential backoff is stable at load 1/(200 ln(n + 1))

This is the proof for a reader. The whole of it is also in Lean; [section 6](#6-where-it-is-in-lean) says where.

## 1. The model

There are n stations, each with a queue. Write q for the number of messages at a station and b for the number of collisions its first message has had; an empty station has b = 0. Let p = λ/n. One step has two parts.

- *Arrivals.* Every station gets a new message with probability p, independently.
- *Sending.* Every station with a message sends its first one with probability 2^(−b), independently. If exactly one station sends, its message leaves and the counter of that station goes back to 0. If two or more send, the counter of each sender goes up by 1.

**Theorem.** Let k be a whole number with 2^k ≥ 8n, and let 0 ≤ λ ≤ 1/(24k + 18). Then, starting empty, the mean time until the system is empty again is finite. In particular this holds for every λ ≤ 1/(200 ln(n + 1)).

## 2. The potential

For a state let

- A = the number of stations with a message,
- U = the sum of min(b, k) over these stations, so 0 ≤ U ≤ kA,
- α = 2n(k + 1) + 1,

and, with both sums over the stations with a message,

  **W = Σ 2^b + α Σ (q − 1) + (2k + 1)(A² + A) − 2A·U.**

W ≥ 0, because 2A·U ≤ 2kA². The claim is that in every state but the empty one, one step lowers W by at least A/4 on average.

The term −2A·U does the work. A collision doubles some of the numbers 2^b, which costs up to 2A·E|S| on average, where S is the set of stations that send; but the same collision raises U by |S|, and −2A·U pays for it exactly, whatever the state is.

## 3. The sending part

Fix the state after the arrivals. Let S be the random set of senders, and let H be the number of senders with b ≥ k.

**The powers of two.** Take a station with a message and counter b. It sends with probability 2^(−b), independently of the others. If it sends, then 2^b goes up by 2^b when somebody else sends too; otherwise it falls by 2^b, except that 1 comes back if the station keeps a message. So its mean change is at most

  2^(−b) · 2^b · (2·P(somebody else sends) − 1) + P(it sends alone and keeps a message),

and P(somebody else sends) ≤ E|S|. Summed over the A stations with a message, the mean change of Σ 2^b is at most

  −A + 2A·E|S| + P(one station sends alone and keeps a message).  (1)

**The rest of W.** Let R = W − Σ 2^b, and let R′ be its value after sending. For every outcome S,

  R′ − R + 2A·|S| + [one station sends alone and keeps a message] ≤ 2A·H.  (2)

- *|S| ≠ 1.* A and the queues do not change, and U goes up by |S| − H. So R′ − R = −2A(|S| − H), and (2) is an equality.
- *One sender, which keeps a message.* A does not change, the queues lose one message, and U falls by u ≤ k. So R′ − R = −α + 2A·u ≤ −2n(k + 1) − 1 + 2nk = −2n − 1, and adding 2A + 1 ≤ 2n + 1 gives at most 0.
- *One sender, with its last message.* A falls by 1 and U by u ≤ k; the other A − 1 stations have U − u ≤ k(A − 1). So R′ − R = −2A(2k + 1) + 2A·u + 2(U − u) ≤ −2A(2k + 1) + 2Ak + 2k(A − 1) = −2A − 2k, and adding 2A gives at most 0.

A station with b ≥ k sends with probability at most 2^(−k), so E H ≤ n·2^(−k) ≤ 1/8. Taking the mean of (2) and adding (1), the terms with E|S| cancel: sending changes W on average by at most −A + 2A·E H ≤ **−3A/4**.

## 4. The arrivals

Now let A and U belong to the state before the arrivals, and suppose that it is not empty, so A ≥ 1. Let ν be the number of empty stations that get a message and m the number of the other stations that do. An empty station has b = 0, so the arrivals raise Σ 2^b by ν, Σ (q − 1) by m and A by ν, and do not change U. W goes up by at most

  ν + α·m + (2k + 1)(2A·ν + ν² + ν).

Here E ν ≤ λ, E ν² ≤ λ + λ², E m = pA, and αp ≤ (2k + 3)λ. With λ ≤ 1 and A ≥ 1 the mean is at most

  λ + (2k + 3)λA + (2k + 1)(2Aλ + 2λ + λ²) ≤ (12k + 9)·λA ≤ **A/2**.

The number of stations with a message does not fall during the arrivals, so the sending part of the same step lowers W by at least 3A/4 on average. Altogether a step from any state but the empty one lowers W by at least A/4 ≥ 1/4 on average.

## 5. The mean return time

This is Foster's argument. Let T be the number of steps until the system is empty, counted from 1. By induction on N, E min(T, N) ≤ 4W(x) from every state x that is not empty: after one step the remaining mean is 0 if the system is empty and at most 4W of the new state if not, so E min(T, N + 1) ≤ 1 + 4·E W(new state) ≤ 1 + 4(W(x) − 1/4) = 4W(x). From the empty state the same step gives E min(T, N) ≤ 1 + 4·E W(state after one step), a finite number that does not depend on N. So E T is finite.

**The constant.** Choose k with 8n ≤ 2^k < 16n. Then k·ln 2 ≤ 4 ln 2 + ln(n + 1), so 24k + 18 ≤ 114 + 34.7·ln(n + 1) ≤ 200·ln(n + 1), because ln(n + 1) ≥ ln 2. ∎

## 6. Where it is in Lean

| Part | File |
|---|---|
| The model and the claim | [`Statement.lean`](Statement.lean) |
| Means over a random set of stations | [`Pick.lean`](Pick.lean) |
| The potential, and inequality (2) for every outcome (`rest_resolve`) | [`Send.lean`](Send.lean) |
| Inequality (1), and the sending part (`send_drift`) | [`Mean.lean`](Mean.lean) |
| The arrivals and a whole step (`next_W`) | [`Arrive.lean`](Arrive.lean) |
| The return time (`stable_of_drift`), the constants, and `result` | [`Proof.lean`](Proof.lean) |
| Small facts that test the definitions; the proof does not use them | [`Sanity.lean`](Sanity.lean) |
