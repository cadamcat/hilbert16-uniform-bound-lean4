import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PulledTagValue
import Hilbert16.CleanRoom.Calculus.TagValue
/-! # Flag identities of pulled values

At a point where the logarithms and backgrounds of a core, pulled back along a graph, are covered at one tag, their
values satisfy the flag identities of the core at the graph input: the exponentials of the free logarithms are the
free coordinates, and every other logarithm is the weighted sum of the exponentials of the later ones plus its
background. Logarithms with the recursion of one background and the same free values are equal. A continuous
difference of two logarithms, with exponential one on a connected set, which vanishes at one point vanishes there.
Source: `02-flags.tex:288–364`; `04-calculus.tex:90–109,223–241,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Logarithms with the recursion of one background and the same free values are equal. -/
theorem logs_eq_of_recursion {L L' B : Fin m → ℂ} (free : ∀ l, L (F.freeNode l) = L' (F.freeNode l))
    (dep : ∀ i, i ∉ range F.freeNode → L i = ∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l) + B i)
    (dep' : ∀ i, i ∉ range F.freeNode → L' i = ∑ l, (F.coefficient i l : ℂ) * Complex.exp (L' l) + B i) :
    L = L' := by
  suffices step : ∀ (d : ℕ) (i : Fin m), m - i.val = d → L i = L' i from funext fun i => step _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i depth
    by_cases node : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := node
      exact free l
    · rw [dep i node, dep' i node]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases later : i < l
      · rw [ih (m - l.val) (by have := Fin.lt_def.mp later; omega) l rfl]
      · rw [F.triangular i l (not_lt.mp later)]
        simp

/-- A continuous function with exponential one on a connected set of the line, which vanishes at one point, vanishes
on the set. -/
theorem eq_zero_of_exp_eq_one {s : Set ℝ} (hs : IsPreconnected s) {u : ℝ → ℂ} (cont : ContinuousOn u s)
    (one : ∀ v ∈ s, Complex.exp (u v) = 1) {v₀ : ℝ} (h₀ : v₀ ∈ s) (zero : u v₀ = 0) : ∀ v ∈ s, u v = 0 := by
  have period : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  let f : ℝ → ℝ := fun w => (u w / (2 * Real.pi * Complex.I)).re
  have fc : ContinuousOn f s := Complex.continuous_re.comp_continuousOn (cont.div_const _)
  have fint (w : ℝ) (hw : w ∈ s) : ∃ n : ℤ, u w = n * (2 * Real.pi * Complex.I) ∧ f w = n := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (one w hw)
    refine ⟨n, hn, ?_⟩
    rw [show f w = (u w / (2 * Real.pi * Complex.I)).re from rfl, hn, mul_div_assoc, div_self period, mul_one,
      Complex.intCast_re]
  have notHalf (w : ℝ) (hw : w ∈ s) (h : f w = 1 / 2 ∨ f w = -1 / 2) : False := by
    obtain ⟨n, -, hn⟩ := fint w hw
    rw [hn] at h
    rcases h with h | h
    · have e : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective e
      omega
    · have e : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective e
      omega
  intro v hv
  obtain ⟨n, hu, hf⟩ := fint v hv
  have f0 : f v₀ = 0 := by simp [f, zero]
  rcases lt_trichotomy n 0 with neg | rfl | pos
  · have le : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    obtain ⟨w, hw, fw⟩ := hs.intermediate_value hv h₀ fc (show (-1 / 2 : ℝ) ∈ Icc (f v) (f v₀) from
      ⟨by rw [hf]; linarith, by rw [f0]; norm_num⟩)
    exact (notHalf w hw (Or.inr fw)).elim
  · simpa using hu
  · have le : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    obtain ⟨w, hw, fw⟩ := hs.intermediate_value h₀ hv fc (show (1 / 2 : ℝ) ∈ Icc (f v₀) (f v) from
      ⟨by rw [f0]; norm_num, by rw [hf]; linarith⟩)
    exact (notHalf w hw (Or.inl fw)).elim

variable {Tag Lift : Type} {n q : ℕ} {b : Space (n + q)}

/-- The flag identities of a core hold for the values at one tag of its logarithms and backgrounds pulled back along
a graph, at a point where all of them are covered. -/
theorem pulled_flag_identity (C : PacketCore Tag F (n + q) b) (G : LiftedVectorFunction Lift (n + k) q)
    (erase : Lift → Tag) (sign : Bool) (j : Fin m) {τ : Lift} {y : ComplexSpace (n + k)}
    (logs : ∀ i, y ∈ liftedTagDomain (G.pullback erase (C.logarithm sign j i)) τ)
    (backs : ∀ i, y ∈ liftedTagDomain (G.pullback erase (C.background sign j i)) τ) :
    (∀ l, Complex.exp (liftedTagValue (G.pullback erase (C.logarithm sign j (F.freeNode l))) τ y) =
        y (Fin.natAdd n l)) ∧
      ∀ i, i ∉ range F.freeNode →
        liftedTagValue (G.pullback erase (C.logarithm sign j i)) τ y =
          ∑ l, (F.coefficient i l : ℂ) *
              Complex.exp (liftedTagValue (G.pullback erase (C.logarithm sign j l)) τ y) +
            liftedTagValue (G.pullback erase (C.background sign j i)) τ y := by
  classical
  rcases Nat.eq_zero_or_pos m with m0 | pos
  · subst m0
    exact ⟨fun l => (F.freeNode l).elim0, fun i => i.elim0⟩
  choose ρL hρL inL using logs
  choose ρB hρB inB using backs
  let g := (ρL ⟨0, pos⟩).graph
  have gTag : G.tag g = τ := hρL ⟨0, pos⟩
  have gIn : y ∈ G.domain g := (inL ⟨0, pos⟩).1
  let x := G.graphInput g y
  have sameInput {r : G.Representative} (hr : G.tag r = τ) (hy : y ∈ G.domain r) : G.graphInput r y = x := by
    change ordinaryGraphInput y (G.value r y) = ordinaryGraphInput y (G.value g y)
    rw [G.overlap r g (hr.trans gTag.symm) ⟨hy, gIn⟩]
  let L : ∀ i, RepresentativeAt (C.logarithm sign j i) (erase τ) x := fun i =>
    { representative := (ρL i).scalar
      contains := by
        have h : G.graphInput (ρL i).graph y ∈ (C.logarithm sign j i).domain (ρL i).scalar := (inL i).2
        rwa [sameInput (hρL i) (inL i).1] at h
      same_lift := (ρL i).same_lift.trans (congrArg erase (hρL i)) }
  let B : ∀ i, RepresentativeAt (C.background sign j i) (erase τ) x := fun i =>
    { representative := (ρB i).scalar
      contains := by
        have h : G.graphInput (ρB i).graph y ∈ (C.background sign j i).domain (ρB i).scalar := (inB i).2
        rwa [sameInput (hρB i) (inB i).1] at h
      same_lift := (ρB i).same_lift.trans (congrArg erase (hρB i)) }
  have valueL (i : Fin m) : liftedTagValue (G.pullback erase (C.logarithm sign j i)) τ y = (L i).value := by
    rw [liftedTagValue_actual _ (hρL i) (inL i)]
    change (C.logarithm sign j i).value (ρL i).scalar (G.graphInput (ρL i).graph y) = _
    rw [sameInput (hρL i) (inL i).1]
    rfl
  have valueB (i : Fin m) : liftedTagValue (G.pullback erase (C.background sign j i)) τ y = (B i).value := by
    rw [liftedTagValue_actual _ (hρB i) (inB i)]
    change (C.background sign j i).value (ρB i).scalar (G.graphInput (ρB i).graph y) = _
    rw [sameInput (hρB i) (inB i).1]
    rfl
  obtain ⟨freeId, depId⟩ := C.flag_identity sign j (erase τ) x L B
  refine ⟨fun l => ?_, fun i hi => ?_⟩
  · rw [valueL, freeId l]
    change ordinaryGraphInput y (G.value g y) (Fin.natAdd (n + q) l) = _
    simp only [ordinaryGraphInput, Fin.append_right]
  · rw [valueL, depId i hi, valueB]
    simp only [valueL]
