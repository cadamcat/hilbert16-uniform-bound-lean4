import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.ActualRequest
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildLabel
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
import Hilbert16.PackageProofs.FiniteChildIsolation.RegularPieces
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
/-!
# The join error at the new join of a child coupling

At the new join `p` the difference of the adjacent pieces of the child coupling
is the isolation formula of the selected child, which decays on the new collar.
Source: 03-separation.tex:1065–1102.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Filter Hilbert16.Blueprint
open InnerProxies.Construction (collar_inward_next)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}



/-- A finite sum formula evaluates to the sum of its terms. -/
private theorem eval_formula_sum {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

/-- The atoms of a finite sum formula are those of its terms. -/
private theorem formula_sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

/-- The atoms of a normalization are exactly the band logarithms. -/
private theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m)
    (a : PacketAtom C) :
    a ∈ (PacketFormula.normalization sign j ν).atoms ↔ ∃ i, a = .logarithm sign j i := by
  simp [PacketFormula.normalization, PacketFormula.atoms, formula_sum_atoms, eq_comm]

/-- A normalization evaluates to the exponential of the weighted band logarithms. -/
private theorem normalization_eval {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (sign : Bool) (j : Fin m) (ν : Space m) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, eval_formula_sum,
    List.map_ofFn, List.sum_ofFn]

/-- The value of a coupled band formula: the band raw times the exponential of
its selected later normalization, evaluated at the band's own determination. -/
private theorem coupled_formula_jet_nil_at {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j p : Fin m} {ell : Space m}
    {D : Set ℂ} (V : FormulaEvaluation E (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
  classical
  obtain ⟨v, hjet, hatom⟩ :=
    Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.formulaEvaluation_empty_at_atoms V hz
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

/-- The scaling coefficients of the level-`p` normalization of the child
coupling vanish off the new index. -/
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

/-- The selected prefix of `p` is unchanged by updating the coefficient at `p`. -/
private theorem childPrefixCoefficients {p : Fin m} {ell : Space m} (a : ℝ) :
    prefixCoefficients (Function.update ell p a) p = prefixCoefficients ell p := by
  funext i
  have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
    intro heq
    exact absurd (congrArg Fin.val heq) (ne_of_lt i.isLt)
  simp only [prefixCoefficients]
  exact Function.update_of_ne hne a ell

/-- The adjacent pieces of the child coupling at the new join differ by the
isolation jet of the selected child. -/
private theorem piece_difference_isolation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {p : Fin m} {ell : Space m} {a : ℝ} (hp : p.val + 1 < m)
    (sign : Bool) (piece : ∀ j : Fin m, j ≤ (⟨p.val + 1, hp⟩ : Fin m) →
      FormulaEvaluation E (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        ((T.geometry.room sign j).domain ∩
          E.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
    {D : Set ℂ} (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    {z : ℂ} (hzS : z ∈ D) (hz : z ∈ (T.geometry.room sign p).collar)
    (hzP : z ∈ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (hzC : z ∈ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a)) :
    (piece p (by change p.val ≤ p.val + 1; omega)).jet [] z -
      (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z = S.jet [] z := by
  classical
  have hzD : z ∈ (T.geometry.room sign p).domain := hz.1
  have hzNext : z ∈ (T.geometry.room sign ⟨p.val + 1, hp⟩).domain :=
    (collar_inward_next T.geometry hp hz).1
  have hprefix := childPrefixCoefficients (p := p) (ell := ell) a
  have hzP' : z ∈ (T.geometry.room sign p).domain ∩
      E.domain sign ⟨p.castSucc, prefixCoefficients (Function.update ell p a) p⟩ :=
    ⟨hzD, by rw [hprefix]; exact hzP⟩
  have hzN' : z ∈ (T.geometry.room sign ⟨p.val + 1, hp⟩).domain ∩
      E.domain sign ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ :=
    ⟨hzNext, by rw [← child_label_next_prefix p ell a hp]; exact hzC⟩
  have hcoeff := fun l : Fin m => childNormalizationCoefficient (p := p) (ell := ell) a hp l
  have hjetP : (piece p (by change p.val ≤ p.val + 1; omega)).jet [] z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
    rw [coupled_formula_jet_nil_at (sign := sign) (j := p) (p := ⟨p.val + 1, hp⟩)
      (ell := Function.update ell p a)
      (piece p (by change p.val ≤ p.val + 1; omega)) Set.inter_subset_left hzP', hprefix]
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
      (piece ⟨p.val + 1, hp⟩ le_rfl) Set.inter_subset_left hzN']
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
  rw [hjetP, hjetN, Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.childIsolation_empty_geometric_on sign p ell a S hzS hz]

theorem child_new_join_error {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) (ε : ℝ) (hε : 0 < ε)
    (hchoice : ChildCollarChoice G a earlier (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H₀ ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation
          ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ())
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          ((((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) (z : ℂ),
        z ∈ (((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign p).collar →
        H.Ready ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path z.re →
        ‖(piece p (by change p.val ≤ p.val + 1; omega)).jet [] z -
          (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path.joinCost p z.re) := by
  classical
  let h : V.History := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S : PacketPathState C := V.state h
  let T : PacketTest F n b S.request := S.family.test ()
  have hzeroth : [] ∈ S.request.derivatives := by
    have hsub := (V.requested G.history (childRequest G a ε hε)
      (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)).2.2.1
    exact hsub G.control.zeroth
  obtain ⟨isoEval, Kiso, ciso, hKiso, hciso, hiso⟩ :=
    exists_child_isolation_estimate (C := C) (V := V) hp G a earlier h
      (V.same_path G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))
      (V.lifts G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))
      hchoice hzeroth
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hiso.and (eventually_isolationCollar_in_domains hp G a earlier h hchoice))
  have hm : 0 < m := by omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : ∀ P : FreePath F, P.smallestNode = last := by
    intro P
    apply Fin.ext
    show P.smallestNode.val = m - 1
    have hP := P.smallest_last
    omega
  let H₀ : RateThreshold m := ⟨[(.logarithm last, Real.exp T₀)]⟩
  have hgate : familyGate S.family H₀ := by
    intro e he
    have hes : e = (.logarithm last, Real.exp T₀) := by simpa [H₀] using he
    obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons last
    exact ⟨t, ht, by rw [hes, hte]⟩
  refine ⟨H₀, hgate, Kiso, ciso, hKiso, hciso, ?_⟩
  intro H hAbove sign piece z hz hzready
  have hH₀ : H₀.Ready T.path z.re := hAbove () z.re hzready
  have hexpT : Real.exp T₀ ≤ T.path.referenceLog last z.re := by
    have hb := hH₀ (.logarithm last, Real.exp T₀) (by simp [H₀])
    simpa [RateExpression.eval] using hb
  have hstartPath : T.path.start < z.re := by
    have h1 : (T.geometry.room sign p).start < z.re := hz.1.1
    have h2 : (T.geometry.room sign p).start = T.geometry.commonStart :=
      T.geometry.common_start sign p
    have h3 : T.path.start ≤ T.geometry.commonStart := T.geometry.path_start
    linarith
  have hlogval : T.path.referenceLog last z.re = Real.exp z.re := by
    rw [← hlast T.path]
    exact T.path.smallest_log z.re hstartPath
  have hTz : T₀ ≤ z.re := by
    rw [hlogval] at hexpT
    exact Real.exp_le_exp.mp hexpT
  have hdom := (hT₀ z.re hTz).2 sign z hz rfl
  have hzD := (⟨⟨hz, hdom.1⟩, hdom.2⟩ : z ∈ (T.geometry.room sign p).collar ∩
    (S.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∩
    (S.evaluation ()).domain sign (PacketLabel.child p (prefixCoefficients ell p) a))
  have hisob := (hT₀ z.re hTz).1 sign z hzD rfl
  rw [piece_difference_isolation (C := C) (ell := ell) (a := a) hp sign piece (isoEval sign)
    hzD hz hdom.1 hdom.2]
  exact hisob

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

