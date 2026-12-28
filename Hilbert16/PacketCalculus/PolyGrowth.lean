import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BelowSideScale
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Growth of polynomial raws from the growth of the input raws

A polynomial raw is a finite sum over collision fibers of products of input
raws at the same depth. Its logarithmic jet size along a word is controlled by
the logarithmic sizes of the input jets along the sublists of the word, with
the degree, fiber and Leibniz counts. Wherever the current scale has a
positive lower bound, the additive constants are absorbed into the scale.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Growth of a polynomial raw on a band room point where the scale is at
least `c > 0`, from affine growth of the input raws along the sublists of the
word. -/
theorem polyOutputGrowthOfInput (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {S Q_base : PacketRequest m n k b}
    (hMO : (polyPrepReq A evalMap p S).Refines Q_base)
    {T_base : PacketTest F n b Q_base} (E_base : PacketEvaluation C T_base)
    (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    {L₀ : PacketRequest m n k b} (hmem : L₀.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (hw : word ∈ W)
    (z : ℂ) (hz : z ∈ (T_base.geometry.room sign j).domain)
    (hlow : c ≤ ((T_base.geometry.determination sign j).scale j z).re)
    (hIn :
      let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
      let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
      ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space j.val),
        β ∈ polyRawSourcePrefixes A sign p j.castSucc α →
        ∀ (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
        logPlusNorm ((((evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base).raw
          sign ⟨j.castSucc, β⟩).jet u z) ≤
          C_in * ((T_base.geometry.determination sign j).scale j z).re + C_in * ent) :
    logPlusNorm (((polyEvalOfBase A evalMap p hMO E_base).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      polyGrowthConst A p (polyGrowthLabels L₀) W C_in c *
          ((T_base.geometry.determination sign j).scale j z).re +
        polyGrowthConst A p (polyGrowthLabels L₀) W C_in c * ent := by
  dsimp only at hIn
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := polyEvalOfBase A evalMap p hMO E_base
  let D_room := E_poly.domain sign ⟨j.castSucc, α⟩
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyEvalOfBase_factor A evalMap p hMO E_base (sign := sign) (j := j) (α := α) e β hβ)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO)
      E_base) sign) j
  have hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := fun _ h => h
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  by_cases hz_poly : z ∈ E_poly.domain sign ⟨j.castSucc, α⟩
  case neg =>
    rw [polyEvalOfBase_jet_off A evalMap p hMO E_base sign _ word hz_poly]
    have hn := polyGrowthConst_nonneg A p (polyGrowthLabels L₀) W C_in hc
    exact (by simp [logPlusNorm] : logPlusNorm (0 : ℂ) = 0).le.trans
      (add_nonneg (mul_nonneg hn (hc.le.trans hlow)) (mul_nonneg hn hent))
  have hagree : (E_poly.raw sign ⟨j.castSucc, α⟩).jet word z = E_scoped.1.jet word z :=
    liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
      hElift rfl z hz_poly hz_poly word
  rw [hagree]
  set S_scale := ((T_base.geometry.determination sign j).scale j z).re with hS_def
  have hS0 : 0 ≤ S_scale := hc.le.trans hlow
  let C_in' := max 0 C_in
  have hCin0 : 0 ≤ C_in' := le_max_left 0 C_in
  have hCin_le : C_in ≤ C_in' := le_max_right 0 C_in
  let Blin := C_in' * (S_scale + ent)
  have hBin0 : 0 ≤ Blin := mul_nonneg hCin0 (add_nonneg hS0 hent)
  let Nf : ℝ := (polyRequestMaxFiberCard A p (polyGrowthLabels L₀) : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  have hNf : (polyMaxFiberCard A sign p j.castSucc α : ℝ) ≤ Nf :=
    Nat.cast_le.mpr (polyMaxFiberCard_le_request A p (mem_polyGrowthLabels hmem))
  let K : ℕ := W.sup List.length
  have hwK : word.length ≤ K := Finset.le_sup hw
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  have hBin : ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space j.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word → logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin := by
    intro e he β hβ u hsub
    refine (hIn e he β hβ u hsub).trans ?_
    have : C_in * S_scale + C_in * ent = C_in * (S_scale + ent) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hCin_le (add_nonneg hS0 hent)
  have hlogLe := polyRawScopedEval_jet_logLe A sign j.castSucc T_base D_room L P E_in hL
    Blin Nf K hBin0 hNf0 z hz_poly word p hBin α hα hNf word (List.Sublist.refl word) hwK
  have haff := polyRawLogBound_affine Blin C_in' 0 Nf Ns (S_scale + ent) hNf0 hNs0
    (by linarith) p
  set c1 := polyRawLogCoeff₁ C_in' Nf Ns p with hc1
  set c0 := polyRawLogCoeff₀ C_in' 0 Nf Ns p with hc0
  have hc1nn : 0 ≤ c1 := polyRawLogCoeff₁_nonneg _ _ _ hCin0 hNf0 hNs0 p
  have hc0nn : 0 ≤ c0 := polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl hNf0 hNs0 p
  have hG : polyGrowthConst A p (polyGrowthLabels L₀) W C_in c = c1 + c0 / c := rfl
  have hc0S : c0 ≤ c0 / c * S_scale := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hlow hc0nn
  have hdiv : 0 ≤ c0 / c := div_nonneg hc0nn hc.le
  calc logPlusNorm (E_scoped.1.jet word z)
      ≤ polyRawLogBound Blin Nf Ns p := hlogLe
    _ ≤ c1 * (S_scale + ent) + c0 := haff
    _ ≤ (c1 + c0 / c) * S_scale + (c1 + c0 / c) * ent := by nlinarith
    _ = _ := by rw [hG]

/-- The factor logarithmic bound only needs the original input prefix
evaluations at this output point. Source: 04-calculus.tex:245–313,407–429. -/
theorem polyOutputLogOfInput (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {S Q_base : PacketRequest m n k b}
    (hMO : (polyPrepReq A evalMap p S).Refines Q_base)
    {T_base : PacketTest F n b Q_base} (E_base : PacketEvaluation C T_base)
    (Y : ℝ) (hY : 0 ≤ Y)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : S.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (hw : word ∈ W)
    (z : ℂ) (hz : z ∈ (T_base.geometry.room sign j).domain)
    (hzD : z ∈ (polyEvalOfBase A evalMap p hMO E_base).domain sign ⟨j.castSucc, α⟩)
    (hIn :
      let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
      let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
      ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space j.val),
        β ∈ polyRawSourcePrefixes A sign p j.castSucc α →
        ∀ (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
        logPlusNorm ((((evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base).raw
          sign ⟨j.castSucc, β⟩).jet u z) ≤ Y) :
    logPlusNorm (((polyEvalOfBase A evalMap p hMO E_base).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      polyRawLogCoeff₁ 1 (polyRequestMaxFiberCard A p (polyGrowthLabels S) : ℝ)
          (((2 ^ (W.sup List.length) : ℕ) : ℝ)) p * Y +
        polyRawLogCoeff₀ 1 0 (polyRequestMaxFiberCard A p (polyGrowthLabels S) : ℝ)
          (((2 ^ (W.sup List.length) : ℕ) : ℝ)) p := by
  dsimp only at hIn
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := polyEvalOfBase A evalMap p hMO E_base
  let D_room := E_poly.domain sign ⟨j.castSucc, α⟩
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyEvalOfBase_factor A evalMap p hMO E_base (sign := sign) (j := j) (α := α) e β hβ)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO)
      E_base) sign) j
  have hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := fun _ h => h
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  have hz_poly : z ∈ E_poly.domain sign ⟨j.castSucc, α⟩ := hzD
  have hagree : (E_poly.raw sign ⟨j.castSucc, α⟩).jet word z = E_scoped.1.jet word z :=
    liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
      hElift rfl z hz_poly hz_poly word
  rw [hagree]
  let Nf : ℝ := (polyRequestMaxFiberCard A p (polyGrowthLabels S) : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  have hNf : (polyMaxFiberCard A sign p j.castSucc α : ℝ) ≤ Nf :=
    Nat.cast_le.mpr (polyMaxFiberCard_le_request A p (mem_polyGrowthLabels hmem))
  let K : ℕ := W.sup List.length
  have hwK : word.length ≤ K := Finset.le_sup hw
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  have hBin : ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space j.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word → logPlusNorm ((E_in e β hβ).jet u z) ≤ Y :=
    fun e he β hβ u hsub => hIn e he β hβ u hsub
  have hlogLe := polyRawScopedEval_jet_logLe A sign j.castSucc T_base D_room L P E_in hL
    Y Nf K hY hNf0 z hz_poly word p hBin α hα hNf word (List.Sublist.refl word) hwK
  have haff := polyRawLogBound_affine Y 1 0 Nf Ns Y hNf0 hNs0 (by linarith) p
  exact hlogLe.trans haff

#print axioms polyOutputLogOfInput
#print axioms polyOutputGrowthOfInput

end Hilbert16.PacketCalculus
