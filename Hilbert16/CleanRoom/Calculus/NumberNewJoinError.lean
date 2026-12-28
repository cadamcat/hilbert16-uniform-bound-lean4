import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# The join error at the new join of the family-level child coupling, at a displayed precision

As `exists_uniform_new_join_error`, with the precision `isolationRate a ε δ κ` of the isolation estimate
(`uniform_child_isolation_estimate_at`). The auxiliary lemmas are those of the source file.

At the new join `p`, the difference of adjacent pieces of every member's coupling at level `p + 1` is
the member's isolation formula on the collar, so it is `O(exp (−c V_p))` with one constant and one
precision at every point ready for any threshold above one gated threshold.
Source: 03-separation.tex:1065–1102,1336–1427.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem eval_formula_sum {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

private theorem formula_sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m)
    (a : PacketAtom C) :
    a ∈ (PacketFormula.normalization sign j ν).atoms ↔ ∃ i, a = .logarithm sign j i := by
  simp [PacketFormula.normalization, PacketFormula.atoms, formula_sum_atoms, eq_comm]

private theorem normalization_eval {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (sign : Bool) (j : Fin m) (ν : Space m) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, eval_formula_sum,
    List.map_ofFn, List.sum_ofFn]

private theorem coupled_formula_jet_nil_at {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j p : Fin m} {ell : Space m}
    {D : Set ℂ} (V : FormulaEvaluation E (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
  classical
  obtain ⟨v, hjet, hatom⟩ :=
    Hilbert16.ChildIsolation.formulaEvaluation_empty_at_atoms V hz
  have hraw : (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ : PacketAtom C) ∈
      (coupledFormula sign j p ell).atoms := by
    simp [coupledFormula, PacketFormula.atoms]
  have hlog : ∀ l : Fin m, (.logarithm sign j l : PacketAtom C) ∈
      (coupledFormula sign j p ell).atoms := by
    intro l
    simp only [coupledFormula, PacketFormula.atoms, List.mem_append]
    exact Or.inr ((normalization_atoms sign j _ _).2 ⟨l, rfl⟩)
  have hrawv : v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) (T.input z) =
      (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := by
    simpa only [PacketAtom.evaluation] using hatom _ hraw
  have hlogv : ∀ l : Fin m, Complex.exp (v (.logarithm sign j l) (T.input z)) =
      (T.geometry.determination sign j).scale l z := by
    intro l
    have h1 : v (.logarithm sign j l) (T.input z) = (E.logarithm sign j l).jet [] z := by
      simpa only [PacketAtom.evaluation] using hatom _ (hlog l)
    rw [h1, E.logarithm_identity sign j l z (hD hz), BandDetermination.scale]
  have heval : (coupledFormula sign j p ell).eval v (T.input z) =
      v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) (T.input z) *
        Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign j).scale l z) := by
    simp only [coupledFormula, PacketFormula.eval]
    rw [normalization_eval]
    refine congrArg (fun w => v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)
      (T.input z) * Complex.exp w) ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hlogv l]
  rw [hjet, heval, hrawv]

private theorem childNormalizationCoefficient {p : Fin m} {ell : Space m} (a : ℝ)
    (hp : p.val + 1 < m) (l : Fin m) :
    (if p ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then Function.update ell p a l else 0) =
      if l = p then a else 0 := by
  by_cases hlp : l = p
  · have h1 : p ≤ l := hlp ▸ le_rfl
    have h2 : l < (⟨p.val + 1, hp⟩ : Fin m) := by
      rw [hlp]
      change p.val < p.val + 1
      omega
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hlp, hlp]
    simp
  · have hnot : ¬(p ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)) := by
      rintro ⟨h1, h2⟩
      exact hlp (Fin.ext (by change p.val ≤ l.val at h1; change l.val < p.val + 1 at h2; omega))
    rw [ite_eq_right hnot, ite_eq_right hlp]

private theorem childPrefixCoefficients {p : Fin m} {ell : Space m} (a : ℝ) :
    prefixCoefficients (Function.update ell p a) p = prefixCoefficients ell p := by
  funext i
  have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
    intro heq
    exact absurd (congrArg Fin.val heq) (ne_of_lt i.isLt)
  simp only [prefixCoefficients]
  exact Function.update_of_ne hne a ell

private theorem piece_difference_isolation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {p : Fin m} {ell : Space m} {a : ℝ} (hp : p.val + 1 < m)
    (sign : Bool) (piece : ∀ j : Fin m, j ≤ (⟨p.val + 1, hp⟩ : Fin m) →
      FormulaEvaluation E (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        ((T.geometry.room sign j).domain ∩
          E.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
    {H : RateThreshold m} (S : FormulaEvaluation E (childIsolationFormula C sign p ell a)
      (T.admittedRegion H sign p .collar))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign p).collar) (hw : T.InWindow H z.re) :
    (piece p (by change p.val ≤ p.val + 1; omega)).jet [] z -
      (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z = S.jet [] z := by
  classical
  have hzD : z ∈ (T.geometry.room sign p).domain := hz.1
  have hzNext : z ∈ (T.geometry.room sign ⟨p.val + 1, hp⟩).domain :=
    (collar_inward_next T.geometry hp hz).1
  have hprefix := childPrefixCoefficients (p := p) (ell := ell) a
  have hpar : z ∈ E.domain sign ⟨p.castSucc, prefixCoefficients (Function.update ell p a) p⟩ := by
    rw [hprefix]
    exact S.atom_domains (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩)
      (by simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]) ⟨hz, hw⟩
  have hchild : z ∈ E.domain sign ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ := by
    rw [← child_label_next_prefix p ell a hp]
    exact S.atom_domains (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
      (by simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]) ⟨hz, hw⟩
  have hcoeff := fun l : Fin m => childNormalizationCoefficient (p := p) (ell := ell) a hp l
  have hjetP : (piece p (by change p.val ≤ p.val + 1; omega)).jet [] z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
    rw [coupled_formula_jet_nil_at (sign := sign) (j := p) (p := ⟨p.val + 1, hp⟩)
      (ell := Function.update ell p a)
      (piece p (by change p.val ≤ p.val + 1; omega)) Set.inter_subset_left ⟨hzD, hpar⟩, hprefix]
    have hsum : (∑ l : Fin m,
        (((if p ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then Function.update ell p a l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign p).scale l z) =
        (a : ℂ) * (T.geometry.determination sign p).scale p z := by
      rw [Finset.sum_eq_single p]
      · rw [hcoeff p, ite_eq_left rfl]
      · intro b _ hb
        rw [hcoeff b, ite_eq_right hb, Complex.ofReal_zero, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ p) hmem
    rw [hsum, mul_comm]
  have hjetN : (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z =
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
    rw [coupled_formula_jet_nil_at (sign := sign) (j := ⟨p.val + 1, hp⟩)
      (p := ⟨p.val + 1, hp⟩) (ell := Function.update ell p a)
      (piece ⟨p.val + 1, hp⟩ le_rfl) Set.inter_subset_left ⟨hzNext, hchild⟩]
    have hsum : (∑ l : Fin m,
        (((if (⟨p.val + 1, hp⟩ : Fin m) ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
          Function.update ell p a l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign ⟨p.val + 1, hp⟩).scale l z) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnot : ¬((⟨p.val + 1, hp⟩ : Fin m) ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)) :=
        fun hc => absurd hc.2 (not_lt.mpr hc.1)
      rw [ite_eq_right hnot, Complex.ofReal_zero, zero_mul]
    rw [hsum, Complex.exp_zero, mul_one,
      ← child_label_next_prefix p ell a hp]
  rw [hjetP, hjetN, Hilbert16.ChildIsolation.childIsolation_empty_scalar sign p ell a S ⟨hz, hw⟩,
    E.logarithm_identity sign p p z hz.1, BandDetermination.scale]

/-- The new-join errors of the family-level child coupling, with one constant and the precision
`isolationRate a ε δ κ`. Source: 03-separation.tex:1065–1102,1336–1427. -/
theorem exists_uniform_new_join_error_at {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : UniformEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hrefines : (childRequestAt C P.request p ell a ε hε).Refines R'')
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ H₀ : RateThreshold m, familyGate S'.family H₀ ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      c = isolationRate a (S'.geometry.epsilon p) δ κ ∧
      ∀ H : RateThreshold m, ThresholdAbove S'.family H H₀ →
      ∀ q sign (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation (S'.evaluation q)
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          (((S'.family.test q).geometry.room sign j).domain ∩
            (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) (z : ℂ),
        z ∈ ((S'.family.test q).geometry.room sign p).collar →
        (S'.family.test q).InWindow H z.re →
        ‖(piece p (by change p.val ≤ p.val + 1; omega)).jet [] z -
            (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
  classical
  obtain ⟨isoEval, K, c, hK, hc, hceq, cpos, hiso⟩ :=
    uniform_child_isolation_estimate_at P a hp U ε hε hsmall S' hrefines hshift hrel hexpr δ hδ hδtree κ hκ hκU
  let bound : ℕ × ℝ → Prop := fun x =>
    (S'.family.test x.1).path.anchor + cpos ≤ x.2 →
    S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
    (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
    z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
      ‖(isoEval x.1 sign).jet [] z‖ ≤
        K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2)
  obtain ⟨H₀, hgate, -, hbound⟩ :=
    (eventually_readyFilter_iff S'.family bound).mp hiso
  -- the earlier-child upgrades hold one position after the anchor: one clock comparison of the family
  obtain ⟨tc, htc_mem, htc_eq⟩ := P.clock
  let joint : RateThreshold m :=
    ⟨H₀.comparisons ++ S'.bounds.threshold.comparisons ++ [(tc.1, cpos)]⟩
  refine ⟨joint, ?_, K, c, hK, hc, hceq, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (hgate e) (S'.bounds.threshold_expressions e)
    · rw [List.mem_singleton] at he
      subst he
      exact hexpr tc htc_mem
  intro H hAbove q sign piece z hz hzready
  have hr := hAbove q z.re hzready.2
  have hready : H₀.Ready (S'.family.test q).path z.re :=
    fun e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
  have hw : (S'.family.test q).InWindow S'.bounds.threshold z.re :=
    ⟨hzready.1, fun e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))⟩
  have hpos : (S'.family.test q).path.anchor + cpos ≤ z.re := by
    have h := hr (tc.1, cpos) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [htc_eq] at h
    change cpos ≤ z.re - (S'.family.test q).path.anchor at h
    linarith
  rw [piece_difference_isolation hp sign piece (isoEval q sign) hz hw]
  exact hbound q z.re (commonStart_lt_of_collar hz) hready hpos hw.2 hzready.1 sign z hz rfl

#print axioms uniform_child_isolation_estimate_at
#print axioms exists_uniform_new_join_error_at

end Hilbert16.CleanRoom
