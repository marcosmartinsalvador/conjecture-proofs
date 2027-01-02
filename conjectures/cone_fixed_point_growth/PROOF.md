# Which groups have Monod's fixed-point property for cones

**Theorem.** A (discrete) group G has the fixed-point property for cones if and only if it is subexponential:
lim |S^n|^(1/n) = 1 for every finite non-empty S ⊆ G.

So there is no finitely generated group of exponential growth with the property (Problem 43 of Monod 2017), and there
are no two groups with the property whose product lacks it (Problem 44). "If" is Monod's Theorem 8(3); the new half is
"only if". Both halves are proved here from the definition.

## Only if

Let S be finite with |S^n|^(1/n) not tending to 1, and T = S ∪ S⁻¹ ∪ {1}. Since |T^n| ≥ |S^n| ≥ 1, there is Q > 1 with
|T^n| ≥ Q^n for infinitely many n. Write l(x) for the least n with x ∈ T^n, on H = ⋃ T^n, and s_n = #{x : l(x) = n}.
Fix 1 < q < Q. Then s_n / q^n is unbounded (otherwise |T^n| = s_0 + … + s_n = O(q^n)), so there are infinitely many
*records* n: s_k / q^k ≤ s_n / q^n for all k ≤ n.

**A tree.** For x ∈ H, x ≠ 1, choose σ(x) ∈ T with l(x σ(x)⁻¹) = l(x) − 1 and put p(x) = x σ(x)⁻¹, the parent of x.
For x ∈ H let A_k(x) be the set of y with l(y) = l(x) + k and p^k(y) = x. Then

* A_k(x) ⊆ x·{z : l(z) = k}, so |A_k(x)| ≤ s_k;
* A_(k+1)(x) is the disjoint union of the A_k(z) over the children z of x (the z with p(z) = x);
* A_n(1) is the whole sphere of radius n.

**A bounded function.** For a record n put f_n(x) = q^(l(x)) |A_(n−l(x))(x)| / s_n if x ∈ H and l(x) ≤ n, and 0 elsewhere. Then
0 ≤ f_n ≤ q^(l(x)) s_(n−l(x)) / s_n ≤ 1, f_n(1) = 1, and q·f_n(x) = Σ f_n(z) over the children z of x when l(x) < n.
Let f be a pointwise limit of the f_n along an ultrafilter on the records. So 0 ≤ f ≤ 1, f(1) = 1, f = 0 outside H, and

  q·f(x) = Σ_(z child of x) f(z)  for x ∈ H.  (*)

**Cutting it in pieces.** For t ∈ T let f_t(z) = f(z) if z ∈ H, z ≠ 1 and σ(z) = t, and 0 otherwise. Then f_t ≥ 0,
Σ_t f_t ≤ f, and by (*) Σ_t f_t(x t) = q·f(x) for every x ∈ G. So the finitely many pieces of f, moved by right translations,
add up to q > 1 times f.

**No invariant integral.** Let V be the space of functions φ on G with |φ| ≤ a finite sum of right translates of f, and
suppose m ≥ 0 is a linear form on V, invariant under right translations. Then
m(f) ≥ Σ m(f_t) = Σ m(f_t(· t)) = q·m(f), so m(f) ≤ 0, hence m(f) = 0, and m = 0 because f dominates V.

**The cone.** Let E be the algebraic dual of V with the topology of pointwise convergence, C the positive forms, and let G act by
right translation. C is proper and weakly complete; the evaluation at 1 is a non-zero point of C with bounded orbit (type
locally bounded); the continuous linear forms on E are the evaluations at elements of V, and the one at f dominates all of them
(type cobounded). A non-zero fixed point would be such an m. So G does not have the property. ∎

## If (known: Monod 2017, Theorem 8(3); here with a direct proof)

Let G be subexponential, C a weakly complete proper cone in E with a representation of locally bounded, cobounded type. Let
φ dominate E′. Replacing φ by a sum of its translates, φ ≥ 0 on C. As φ dominates, some point x of a bounded orbit has
φ(x) > 0. For T finite, symmetric, containing 1, and q < 1, put Λ(λ) = Σ_n q^n Σ_(g ∈ T^n) λ(g x) for λ ∈ E′; the sum
converges since |T^n| grows subexponentially and the orbit is bounded. For λ ≥ 0 on C and s ∈ T, sT^n ⊆ T^(n+1) gives
q·Λ(λ) ≤ Λ(λ∘s) ≤ q⁻¹·Λ(λ). So the values of Λ/Λ(φ) at a fixed λ stay bounded as T grows and q → 1, and an ultrafilter limit μ exists, is
invariant, has μ(φ) = 1, and is a pointwise limit of points of C. As C is weakly complete, μ is a point of C. ∎

## Products

If S ⊆ G₁ × G₂ is finite with projections S₁, S₂, then 1 ≤ |S^n| ≤ |S₁^n|·|S₂^n|. So subexponential groups are closed under products,
and by the theorem so are the groups with the property.

## What it says about the other questions

* Question 46 of the same paper (is supramenability the same as the property for cones?) is now the same question as
  Rosenblatt's of 1974: is every supramenable group subexponential? So is the conjecture in Monod's paper of December 2025
  (arXiv 2512.13829) that some supramenable group lacks the property.
* Nothing here decides Rosenblatt's question: f takes infinitely many values near 0, and a subset of G would need a
  function with values 0 and 1.
