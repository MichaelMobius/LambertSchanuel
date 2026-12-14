import LambertSchanuel.ResultantGcd
import LambertSchanuel.TheoremE

/-! Algebraic lifting of infinitely many reduced solutions to infinitely many
nondegenerate collisions in Proposition E. The infinitude of the reduced
exponential-polynomial zero set remains an explicit analytic hypothesis. -/
namespace LambertSchanuel
open Polynomial

/-- Critical values of a nonconstant complex polynomial form a finite set. -/
theorem finite_critical_values (g : ℂ[X]) (hg : 0 < g.natDegree) :
    Set.Finite (g.eval '' {x : ℂ | g.derivative.eval x = 0}) := by
  classical
  have hd : g.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hg.ne'
  have hf : Set.Finite {x : ℂ | g.derivative.eval x = 0} := by
    refine g.derivative.roots.toFinset.finite_toSet.subset ?_
    intro x hx
    change x ∈ g.derivative.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hd]
    exact hx
  exact hf.image _

/-- Every noncritical fibre of a polynomial of degree at least two
contains two distinct complex points. -/
theorem two_distinct_preimages (g : ℂ[X]) (hg : 2 ≤ g.natDegree) (y : ℂ)
    (hy : y ∉ g.eval '' {x : ℂ | g.derivative.eval x = 0}) :
    ∃ z w : ℂ, z ≠ w ∧ g.eval z = y ∧ g.eval w = y := by
  let f := g - C y
  have hf : 2 ≤ f.natDegree := by
    dsimp [f]
    rwa [Polynomial.natDegree_sub_C]
  have hfp : 0 < f.natDegree := by omega
  have hfd : f.degree ≠ 0 := ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hfp)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f hfd
  have hgz : g.eval z = y := by
    have hz' : f.eval z = 0 := hz
    simpa [f, sub_eq_zero] using hz'
  have hdz : g.derivative.eval z ≠ 0 := by
    intro hz0
    exact hy ⟨z, hz0, hgz⟩
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    rw [hq, Polynomial.natDegree_zero] at hf
    omega
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0,
    Polynomial.natDegree_X_sub_C] at hdeg
  have hqp : 0 < q.natDegree := by omega
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root q
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hqp))
  have hw' : q.eval w = 0 := hw
  have hgw : g.eval w = y := by
    have hfw : f.eval w = 0 := by rw [hq, Polynomial.eval_mul, hw', mul_zero]
    simpa [f, sub_eq_zero] using hfw
  refine ⟨z, w, ?_, hgz, hgw⟩
  intro hzw
  have he := congrArg (fun p : ℂ[X] => p.derivative.eval z) hq
  have hqz : q.eval z = 0 := by rw [hzw]; exact hw'
  have hd0 : g.derivative.eval z = 0 := by
    simpa [f, Polynomial.derivative_sub, Polynomial.derivative_mul, hqz] using he
  exact hdz hd0

/-- Infinitely many points in the base with a two-point fibre give
infinitely many distinct pairs. This uses no analytic result. -/
theorem infinite_pairs_of_infinite_good_values (g : ℂ[X]) (hg : 2 ≤ g.natDegree)
    (S : Set ℂ) (hS : S.Infinite) :
    {p : ℂ × ℂ | p.1 ≠ p.2 ∧ g.eval p.1 = g.eval p.2 ∧ g.eval p.1 ∈ S}.Infinite := by
  let B := g.eval '' {x : ℂ | g.derivative.eval x = 0}
  let T := {p : ℂ × ℂ | p.1 ≠ p.2 ∧ g.eval p.1 = g.eval p.2 ∧ g.eval p.1 ∈ S}
  have hB : B.Finite := finite_critical_values g (by omega)
  have hgood : (S \ B).Infinite := hS.sdiff hB
  have hsub : S \ B ⊆ (fun p : ℂ × ℂ => g.eval p.1) '' T := by
    intro y hy
    obtain ⟨z, w, hzw, hz, hw⟩ := two_distinct_preimages g hg y hy.2
    exact ⟨(z,w), ⟨hzw, hz.trans hw.symm, by rw [hz]; exact hy.1⟩, hz⟩
  exact Set.Infinite.of_image _ (hgood.mono hsub)

/-- The outstanding analytic infinitude premise for the reduced equation
is sufficient for the collision conclusion of Proposition E. The two
original polynomials are explicit compositions with the common factor. -/
theorem infinite_collisions_of_reduced_solutions
    (A B g : ℂ[X]) (hg : 2 ≤ g.natDegree) (a : ℂ)
    (hS : {y : ℂ | A.eval y * Complex.exp (B.eval y) = a ∧ B.eval y ≠ 0}.Infinite) :
    {p : ℂ × ℂ | p.1 ≠ p.2 ∧
      (A.comp g).eval p.1 * Complex.exp ((B.comp g).eval p.1) = a ∧
      (A.comp g).eval p.2 * Complex.exp ((B.comp g).eval p.2) = a ∧
      (B.comp g).eval p.1 = (B.comp g).eval p.2 ∧ (B.comp g).eval p.1 ≠ 0}.Infinite := by
  apply (infinite_pairs_of_infinite_good_values g hg _ hS).mono
  intro p hp
  rcases hp with ⟨hne, heq, hsol, hnz⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_comp]
  refine ⟨hne, hsol, ?_, ?_, hnz⟩
  · rw [← heq]
    exact hsol
  · rw [heq]

end LambertSchanuel
