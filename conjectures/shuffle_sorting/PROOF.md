# The proof in words

n = 2^d. All inputs are 0-1 (`Shuf.lean`, `sorts_of_bool`: the 0-1 principle). "Zeros" are the small items.

1. **Passes** (`Pass`, `Shuf`). d shuffle steps are one pass: boxes along the last bit, then along the next one, down to the first. A pass can also work on 2^K-blocks side by side.
2. **Rearranging** (`Benes`). Any fixed permutation of the wires is a descending pass times an ascending one (Hall's theorem, bit by bit), and an ascending pass is a descending
   one between two bit reversals, each of three passes of exchanges. Eight passes in all. So "a round = any relabelling, a pass inside each block of 2^K wires, any relabelling" costs
   seventeen passes (`Real`).
3. **Few outcomes** (`Bf`, `Count`). A comparator pass on {0,1}^K makes every 0-1 input monotone. Whatever set of wires the outputs can fill in
   all possible ways is an antichain in each cube, so it has at most K choose K/2 wires per cube (Sperner), and by the Sauer-Shelah lemma there are few outputs: a union bound over all of them is affordable.
4. **Approximate sorter** (`Prob`, `Polar`, `Split`, `Ends`, `GadgetA`, `Num`, `NumB`). A random fixed rearrangement of the outputs, then butterflies on small groups: the share q of zeros in a
   group goes to q^2 and 2q - q^2 at each comparison, so nearly all groups become pure. With B = 2^beta, B^150 <= K, two rounds split a bag of wires so that
   all but a B^{-power} share of the items is on the right side of every one of B thresholds (`gadgetB`), and two rounds put nearly all of the few extreme items into a small fixed set (`gadgetA`).
5. **The tree of bags** (`Bag`, `Balance`, `Step`, `Dual`, `Local`, `Grow`), after Ajtai, Komlos and Szemeredi, and Paterson, but with B children instead of 2. The bag at depth i has at most
   n B^{5i-t} wires at time t; each bag sends a small part up and the rest down in B equal parts. The number of items on level i that are too far from their place by k levels stays below
   n B^{5i} / B^{t+10+9k} (`SL`, `SR`). Every step of the tree is four rounds (`tree_exists`).
6. **Stopping** (`Phase`). After T0 - 3 steps, with d = K + beta T0, the last bound is below 1 for every bag deep enough. So, apart from the few wires of the shallow bags, every wire knows the place of
   its item up to one block of n / B^J wires, where beta J is about d/16.
7. **Finishing** (`Window`). The blocks are sorted side by side by the same method (smaller d), then neighbouring blocks are merged, first the even pairs and then the odd ones, and at the end the unused
   wires are merged in. Each merge is one butterfly on a circular 0-1 sequence (`bf_cyc`), nine passes with its rearrangement.
8. **Counting** (`Recur`). T(d) <= T(d - beta J) + 68 T0 + 83, with T0 <= d/beta and beta about log2(d)/150; for small d, Batcher's way, T(d+1) <= T(d) + 25. Together T(d) log2 d <= 2,000,000 d, and each pass is d steps.

The lower bound (Plaxton and Suel 1992; here in Lean by the same idea with a short count):

9. **Labels** (`Low`). A pass treats every order in the same way, so a label pattern on the inputs decides where the items of one label go, as long as no two of them meet (`Route`).
10. **One pass** (`LowPass`, `LowRec`, `one_pass`). Split on the last bit. Both halves have classes of items that never met; shift the class numbers of one half by a s < 2d chosen by averaging, and drop the
    few items that would meet an item of their own class. Of A items with one label at least A/(4d^2 + 2) keep one new label and never meet in this pass (`one_class`).
11. **Counting** (`LowNet`). After T passes 2^d/(4d^2 + 2)^T items have never met; exchanging two of them would not be noticed, so if the network sorts there is only one (`not_sorted`). So
    2^d <= (4d^2 + 2)^T, and d^2 <= 864 (steps) log2 d (`steps_lower`).

Credit: the tree is the idea of Ajtai, Komlos and Szemeredi (1983) in the form of Paterson (1990); the lower bound is due to Plaxton and Suel (1992).
What seems to be new: a few passes can do the work of a constant times log d levels of that tree, because after one pass only few outcomes are left.
