import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Polynomial growth at a scoped recursive source evaluation -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Finite polynomial jet growth on a chosen scoped operand domain.
Source: 04-calculus.tex:245–268,280–309. -/
theorem polyRawScopedEval_growth (A : PacketTuple C s)
    {Q : PacketRequest m n k b} (T : PacketTest F n b Q)
    (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (sign : Bool) (j : Fin m) (q : PacketPolynomial s) (α : Space j.val)
    (D_room : Set ℂ) (L_lift : Tag) (P : Space j.val → Prop)
    (E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T.input)
    (hL : ∀ (e : Fin s) (β : Space j.val) (used : P β), (E_in e β used).lift = L_lift)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α, P β)
    (L : Finset (Bool × PacketLabel m)) (hmem : (sign, ⟨j.castSucc, α⟩) ∈ L)
    (word : List (ComplexDerivativeSlot (n + k)))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (hw : word ∈ W)
    (z : ℂ) (hz : z ∈ D_room)
    (hlow : c ≤ ((T.geometry.determination sign j).scale j z).re)
    (hIn : ∀ e, q.UsesInput e → ∀ β (used : P β),
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist word →
      logPlusNorm ((E_in e β used).jet u z) ≤
        C_in * ((T.geometry.determination sign j).scale j z).re + C_in * ent) :
    logPlusNorm ((polyRawScopedEval A sign j.castSucc T D_room L_lift P E_in hL q α hα).1.jet word z) ≤
      polyGrowthConst A q L W C_in c * ((T.geometry.determination sign j).scale j z).re +
        polyGrowthConst A q L W C_in c * ent := by
  set S_scale := ((T.geometry.determination sign j).scale j z).re with hS_def
  have hS0 : 0 ≤ S_scale := hc.le.trans hlow
  let C_in' := max 0 C_in
  have hCin0 : 0 ≤ C_in' := le_max_left 0 C_in
  have hCin_le : C_in ≤ C_in' := le_max_right 0 C_in
  let Blin := C_in' * (S_scale + ent)
  have hBin0 : 0 ≤ Blin := mul_nonneg hCin0 (add_nonneg hS0 hent)
  let Nf : ℝ := (polyRequestMaxFiberCard A q L : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  have hNf : (polyMaxFiberCard A sign q j.castSucc α : ℝ) ≤ Nf :=
    Nat.cast_le.mpr (polyMaxFiberCard_le_request A q hmem)
  let K : ℕ := W.sup List.length
  have hwK : word.length ≤ K := Finset.le_sup hw
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  have hBin : ∀ (e : Fin s), q.UsesInput e → ∀ (β : Space j.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word → logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin := by
    intro e he β hβ u hsub
    refine (hIn e he β hβ u hsub).trans ?_
    have hrewrite : C_in * S_scale + C_in * ent = C_in * (S_scale + ent) := by ring
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right hCin_le (add_nonneg hS0 hent)
  have hlogLe := polyRawScopedEval_jet_logLe A sign j.castSucc T D_room L_lift P E_in hL
    Blin Nf K hBin0 hNf0 z hz word q hBin α hα hNf word (List.Sublist.refl word) hwK
  have haff := polyRawLogBound_affine Blin C_in' 0 Nf Ns (S_scale + ent) hNf0 hNs0
    (by linarith) q
  set c1 := polyRawLogCoeff₁ C_in' Nf Ns q with hc1
  set c0 := polyRawLogCoeff₀ C_in' 0 Nf Ns q with hc0
  have hc1nn : 0 ≤ c1 := polyRawLogCoeff₁_nonneg _ _ _ hCin0 hNf0 hNs0 q
  have hc0nn : 0 ≤ c0 := polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl hNf0 hNs0 q
  have hG : polyGrowthConst A q L W C_in c = c1 + c0 / c := rfl
  have hc0S : c0 ≤ c0 / c * S_scale := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hlow hc0nn
  have hdiv : 0 ≤ c0 / c := div_nonneg hc0nn hc.le
  calc logPlusNorm ((polyRawScopedEval A sign j.castSucc T D_room L_lift P E_in hL q α hα).1.jet word z)
      ≤ polyRawLogBound Blin Nf Ns q := hlogLe
    _ ≤ c1 * (S_scale + ent) + c0 := haff
    _ ≤ (c1 + c0 / c) * S_scale + (c1 + c0 / c) * ent := by nlinarith
    _ = _ := by rw [hG]

/- Source: 04-calculus.tex:245–268,280–309.
Use polyOutputGrowthOfInput as the existing numerical argument, retaining the
SAME parent p-preparation and applying polyRawScopedEval_jet_logLe to q.
The supplied source-prefix coverage hα replaces its parent-label coverage
construction. The finite labels L and words W give the actual fiber and word
bounds for q. The final affine absorption uses c<=Re(scale) and ent>=0.
-/
/-- A recursive sub-expression has its own finite polynomial growth constant
on the same prepared parent inputs.
Source: 04-calculus.tex:245–268,280–309. -/
theorem polySubBandScopedEval_growth (A : PacketTuple C s)
    (evalMap : ∀ e, LooseEvaluationMap C (A.core e))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (sign : Bool) (j : Fin m) (q : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).labels)
    (L : Finset (Bool × PacketLabel m)) (hmem : (sign, ⟨j.castSucc, α⟩) ∈ L)
    (word : List (ComplexDerivativeSlot (n + k)))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (hw : word ∈ W)
    (z : ℂ) (hz : z ∈ (polyOperandBand A evalMap p R Q hsrc E sign j))
    (hlow : c ≤ ((T.geometry.determination sign j).scale j z).re)
    (hIn :
      let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
      let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
      ∀ e, q.UsesInput e → ∀ β : Space j.val,
        (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist word →
          logPlusNorm ((((evalMap e).evaluateOverlay ((P_prep.source e).trans hsrc) E).raw
            sign ⟨j.castSucc, β⟩).jet u z) ≤
            C_in * ((T.geometry.determination sign j).scale j z).re + C_in * ent) :
    logPlusNorm ((polySubBandScopedEval A evalMap p R Q hsrc E sign j q α hα).jet word z) ≤
      polyGrowthConst A q L W C_in c * ((T.geometry.determination sign j).scale j z).re +
        polyGrowthConst A q L W C_in c * ent := by
  dsimp only at hIn
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let D_room := (polyOperandBand A evalMap p R Q hsrc E sign j)
  let L_lift := E.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hsrc) E
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyOperandBand_subset A evalMap p R Q hsrc E sign j e β hβ)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β),
      (E_in e β hβ).lift = L_lift := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hsrc) E
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift
      ((P_prep.source e).trans hsrc) E) sign) j
  change logPlusNorm
      ((polyRawScopedEval A sign j.castSucc T D_room L_lift P E_in hL q α hα).1.jet word z) ≤ _
  exact polyRawScopedEval_growth A T C_in ent c hc hent sign j q α
    D_room L_lift P E_in hL hα L hmem word W hw z hz hlow hIn

/-- A recursive child uses the next-band growth coefficient on the actual
incoming fringe of its prepared operands. -/
theorem polySubFringeScopedEval_growth (A : PacketTuple C s)
    (evalMap : ∀ e, LooseEvaluationMap C (A.core e))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (t : TransitionRequest m) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space (t.band.val + 1))
    (hα : ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p R t hj β)
    (L : Finset (Bool × PacketLabel m))
    (hmem : (t.sign, ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, α⟩) ∈ L)
    (word : List (ComplexDerivativeSlot (n + k)))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (hw : word ∈ W)
    (z : ℂ) (hz : z ∈ polyOperandFringe A evalMap p R Q hsrc E t.sign t.band)
    (hlow : c ≤ ((T.geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re)
    (hIn : ∀ e, q.UsesInput e → ∀ β (used : PolyFringeOperandRequested A p R t hj β),
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist word →
      logPlusNorm ((polyFringeInputEvaluation A evalMap p R Q hsrc E t hj e β used).jet u z) ≤
        C_in * ((T.geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
          C_in * ent) :
    logPlusNorm ((polySubFringeScopedEval A evalMap p R Q hsrc E t hj q α hα).jet word z) ≤
      polyGrowthConst A q L W C_in c *
        ((T.geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
      polyGrowthConst A q L W C_in c * ent :=
  polyRawScopedEval_growth A T C_in ent c hc hent t.sign ⟨t.band.val + 1, hj⟩ q α
    (polyOperandFringe A evalMap p R Q hsrc E t.sign t.band) (E.lift t.sign ⟨t.band.val + 1, hj⟩)
    (PolyFringeOperandRequested A p R t hj) (polyFringeInputEvaluation A evalMap p R Q hsrc E t hj)
    (polyFringeInputEvaluation_lift A evalMap p R Q hsrc E t hj) hα L hmem word W hw z hz hlow hIn

end Hilbert16.PacketCalculus.SourceAlgebra
