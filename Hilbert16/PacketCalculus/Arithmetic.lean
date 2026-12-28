import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Polynomial packet assembly

The ordinary-terminal polynomial core and its finite request plan are assembled
with availability and the three differentiated analytic response obligations.
Source: 04-calculus.tex:95–109,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.Retest Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Nonnegativity of the current determination scale on every band room for
any packet test. -/
theorem packetTestScale_nonneg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    0 ≤ ((T.geometry.determination sign j).scale j z).re := by
  have href := T.geometry.reference_positive sign j j z.re hz.1
  have hpositive : 0 < T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact le_of_lt (hpositive.trans_le
    (T.geometry.retained_buffer sign j j z le_rfl hz))

/-- Nonnegativity of the current determination scale on every band room for
controlled tests on `(polyOrdinaryPlan A p D R).working`. -/
theorem polyOrdinaryScale_nonneg (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (ι : Type)
    (Atests : ControlledPacketTests F b (polyOrdinaryPlan A p D R).working ι)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((Atests.test i).geometry.room sign j).domain) :
    0 ≤ (((Atests.test i).geometry.determination sign j).scale j z).re :=
  packetTestScale_nonneg (Atests.test i) sign j z hz

/-- Every normalization request in `(polyOrdinaryPlan A p D R).working` is
realized on its owning band room by the lifted band-monomial formula
evaluation. -/
def polyOrdinaryNormalization (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (ι : Type)
    (Atests : ControlledPacketTests F b (polyOrdinaryPlan A p D R).working ι)
    (E : ∀ i, PacketEvaluation (polyOrdinaryTerminalCore A p) (Atests.test i))
    (i : ι) (sign : Bool) (r : NormalizationRequest m)
    (_ : r ∈ (polyOrdinaryPlan A p D R).working.normalizations) :
    FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
      ((Atests.test i).geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    bandMonomialFormulaEvaluation (E i) sign r.band (fun l => -r.exponent l)

/-- The selected background representative is available at its actual use
in the evaluation window. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem polyOrdinaryBackgroundDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b)
    {T : PacketTest F n b (polyOrdinaryPlan A p D R).working}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    {z : ℂ} (hw : T.InWindow E.coverageThreshold z.re)
    (demand : T.BackgroundDemandAt (polyOrdinaryPlan A p D R).working l sign ⟨j.castSucc, α⟩ z) :
    z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
  obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := demand
  have h := (E.coverAtOfWindow hw).2 v hv l hb ho hz
  rw [hs, he] at h
  exact h

/-- Raw and background source objects have their evaluations on the corresponding
admitted source region. Source: 03-separation.tex:91–147,174–205 and
04-calculus.tex:95–109,245–313,407–415. -/
theorem polyOrdinaryRequestedSourceDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b)
    {T : PacketTest F n b (polyOrdinaryPlan A p D R).working}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (polyOrdinaryTerminalCore A p))
    (requested : RequestedSourceObject (polyOrdinaryPlan A p D R).working sign j a) :
    T.sourceRegion E.coverageThreshold sign j a ⊆ a.domain E := by
  intro z hz
  rcases requested with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact (E.coverAtOfWindow hz.1.2).1 sign _ hz.2
  · exact hz.1.1.1
  · exact polyOrdinaryBackgroundDomain A p D R E sign j α l hz.1.2 hz.2

/-- Map a packet atom of `polyOrdinaryTerminalCore A p` to the corresponding atom of `C`. -/
def polyToBaseAtom (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketAtom (polyOrdinaryTerminalCore A p) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- Predicate for packet atoms that do not reference `.raw`. -/
def PolyIsNonRawAtom {C' : PacketCore Tag F n b} : PacketAtom C' → Prop
  | .raw _ _ => False
  | .backgroundRaw _ _ _ => True
  | .background _ _ _ => True
  | .logarithm _ _ _ => True
  | .cutoff _ => True

/-- Map a packet formula of `polyOrdinaryTerminalCore A p` to the corresponding formula of `C`. -/
def polyToBaseFormula (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketFormula (polyOrdinaryTerminalCore A p) → PacketFormula C
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (polyToBaseAtom A p a)
  | .add f g => .add (polyToBaseFormula A p f) (polyToBaseFormula A p g)
  | .mul f g => .mul (polyToBaseFormula A p f) (polyToBaseFormula A p g)
  | .inv f => .inv (polyToBaseFormula A p f)
  | .exp f => .exp (polyToBaseFormula A p f)
  | .differentiate slot f => .differentiate slot (polyToBaseFormula A p f)

/-- Predicate for packet formulas whose atoms are all non-raw. -/
def PolyIsNonRawFormula {C' : PacketCore Tag F n b} : PacketFormula C' → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom a => PolyIsNonRawAtom a
  | .add f g => PolyIsNonRawFormula f ∧ PolyIsNonRawFormula g
  | .mul f g => PolyIsNonRawFormula f ∧ PolyIsNonRawFormula g
  | .inv f => PolyIsNonRawFormula f
  | .exp f => PolyIsNonRawFormula f
  | .differentiate _ f => PolyIsNonRawFormula f

private theorem polyIsNonRawAtom_of_mem_atoms {C' : PacketCore Tag F n b}
    {f : PacketFormula C'} (hf : PolyIsNonRawFormula f) :
    ∀ a ∈ f.atoms, PolyIsNonRawAtom a := by
  induction f with
  | constant _ => intro _ h; cases h
  | coordinate _ => intro _ h; cases h
  | atom a =>
    intro b hb
    rcases List.mem_singleton.mp hb with rfl
    exact hf
  | add f g ihf ihg =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ihf hf.1 a ha
    · exact ihg hf.2 a ha
  | mul f g ihf ihg =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ihf hf.1 a ha
    · exact ihg hf.2 a ha
  | inv f ih => exact ih hf
  | exp f ih => exact ih hf
  | differentiate _ f ih => exact ih hf

private theorem polyToBaseAtom_mem_atoms (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula (polyOrdinaryTerminalCore A p))
    {a : PacketAtom (polyOrdinaryTerminalCore A p)} (ha : a ∈ f.atoms) :
    polyToBaseAtom A p a ∈ (polyToBaseFormula A p f).atoms := by
  induction f with
  | constant _ => cases ha
  | coordinate _ => cases ha
  | atom b =>
    rcases List.mem_singleton.mp ha with rfl
    exact List.mem_singleton.mpr rfl
  | add f g ihf ihg =>
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (ihf ha)
    · exact List.mem_append_right _ (ihg ha)
  | mul f g ihf ihg =>
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (ihf ha)
    · exact List.mem_append_right _ (ihg ha)
  | inv _ ih => exact ih ha
  | exp _ ih => exact ih ha
  | differentiate _ _ ih => exact ih ha

private theorem polyToBaseFormula_eval (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula (polyOrdinaryTerminalCore A p))
    (v_base : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    f.eval (fun a => v_base (polyToBaseAtom A p a)) =
      (polyToBaseFormula A p f).eval v_base := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    funext x
    exact congrArg₂ (· + ·) (congrFun ihf x) (congrFun ihg x)
  | mul f g ihf ihg =>
    funext x
    exact congrArg₂ (· * ·) (congrFun ihf x) (congrFun ihg x)
  | inv f ih =>
    funext x
    exact congrArg Inv.inv (congrFun ih x)
  | exp f ih =>
    funext x
    exact congrArg Complex.exp (congrFun ih x)
  | differentiate slot f ih =>
    funext x
    change complexIndependentJet [slot] (f.eval _) x =
      complexIndependentJet [slot] ((polyToBaseFormula A p f).eval v_base) x
    rw [ih]

private theorem polyToBaseFormula_regularAt (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula (polyOrdinaryTerminalCore A p))
    (v_base : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (polyToBaseFormula A p f).RegularAt v_base x →
      f.RegularAt (fun a => v_base (polyToBaseAtom A p a)) x := by
  induction f with
  | constant _ => exact id
  | coordinate _ => exact id
  | atom _ => exact id
  | add _ _ ihf ihg =>
    rintro ⟨hf, hg⟩
    exact ⟨ihf hf, ihg hg⟩
  | mul _ _ ihf ihg =>
    rintro ⟨hf, hg⟩
    exact ⟨ihf hf, ihg hg⟩
  | inv f ih =>
    rintro ⟨hf, hne⟩
    refine ⟨ih hf, ?_⟩
    rwa [polyToBaseFormula_eval]
  | exp _ ih => exact ih
  | differentiate _ _ ih => exact ih

/-- Transport a `FormulaEvaluation` of a non-raw formula from `E_base` to
`M.evaluateOverlay hMO E_base`, preserving `.jet` definitionally. -/
def polyFormulaEvaluationOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    {S Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare S).Refines Q_base)
    {T : PacketTest F n b Q_base} (E_base : PacketEvaluation C T)
    {f : PacketFormula (polyOrdinaryTerminalCore A p)}
    {f_base : PacketFormula C}
    (hf : PolyIsNonRawFormula f)
    (heq : polyToBaseFormula A p f = f_base)
    {D_set : Set ℂ}
    (F_base : FormulaEvaluation E_base f_base D_set) :
    FormulaEvaluation
      ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay hMO E_base)
      f D_set where
  atom_domains a ha := by
    subst heq
    have hnoraw := polyIsNonRawAtom_of_mem_atoms hf a ha
    have hmem := polyToBaseAtom_mem_atoms A p f ha
    cases a with
    | raw _ _ => exact False.elim hnoraw
    | backgroundRaw l sign α => exact F_base.atom_domains (.backgroundRaw l sign α) hmem
    | background sign j l =>
      let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
      exact fun _ hz => T.mem_weaken_domain_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl
        (F_base.atom_domains (.background sign j l) hmem hz)
    | logarithm sign j l =>
      let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
      exact fun _ hz => T.mem_weaken_domain_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl
        (F_base.atom_domains (.logarithm sign j l) hmem hz)
    | cutoff c => exact F_base.atom_domains (.cutoff c) hmem
  jet := F_base.jet
  local_formula z hz := by
    subst heq
    obtain ⟨W, v_base, hWopen, hzW, hrep, hreg, hjet⟩ := F_base.local_formula z hz
    refine ⟨W, fun a => v_base (polyToBaseAtom A p a),
      hWopen, hzW, ?_, ?_, ?_⟩
    · intro a ha
      have hnoraw := polyIsNonRawAtom_of_mem_atoms hf a ha
      have hmem := polyToBaseAtom_mem_atoms A p f ha
      cases a with
      | raw _ _ => exact False.elim hnoraw
      | backgroundRaw l sign α => exact hrep (.backgroundRaw l sign α) hmem
      | background sign j l => exact hrep (.background sign j l) hmem
      | logarithm sign j l => exact hrep (.logarithm sign j l) hmem
      | cutoff c => exact hrep (.cutoff c) hmem
    · intro x hx
      exact polyToBaseFormula_regularAt A p f v_base x (hreg x hx)
    · intro word
      rw [polyToBaseFormula_eval]
      exact hjet word

theorem polyToBaseFormula_sum (A : PacketTuple C s) (p : PacketPolynomial s)
    (fs : List (PacketFormula (polyOrdinaryTerminalCore A p))) :
    polyToBaseFormula A p (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map (polyToBaseFormula A p)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (polyToBaseFormula A p f).add
      (polyToBaseFormula A p (PacketFormula.sum fs)) =
      (polyToBaseFormula A p f).add
      (PacketFormula.sum (fs.map (polyToBaseFormula A p)))
    rw [ih]

theorem polyToBaseFormula_backgroundTransition (A : PacketTuple C s)
    (p : PacketPolynomial s)
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    polyToBaseFormula A p (PacketFormula.backgroundTransition l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    polyToBaseFormula, polyToBaseAtom, polyToBaseFormula_sum, List.map_map]
  rfl

theorem polyIsNonRawFormula_sum {C' : PacketCore Tag F n b}
    (fs : List (PacketFormula C')) (hfs : ∀ f ∈ fs, PolyIsNonRawFormula f) :
    PolyIsNonRawFormula (PacketFormula.sum fs) := by
  induction fs with
  | nil => exact trivial
  | cons f fs ih =>
    exact ⟨hfs f List.mem_cons_self, ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))⟩

theorem polyIsNonRawFormula_backgroundTransition (A : PacketTuple C s)
    (p : PacketPolynomial s)
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    PolyIsNonRawFormula
      (PacketFormula.backgroundTransition
        (C := polyOrdinaryTerminalCore A p) l sign j terms) := by
  refine ⟨trivial, trivial, ?_⟩
  apply polyIsNonRawFormula_sum
  intro f hf
  rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- Merged threshold combining `B_base.threshold` and a raw-side threshold. -/
def polyMergedThreshold
    {Q_base : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q_base ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (rawThreshold : RateThreshold m) : RateThreshold m :=
  ⟨B_base.threshold.comparisons ++ rawThreshold.comparisons⟩

theorem polyMergedThreshold_ready_base
    {Q_base : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q_base ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (rawThreshold : RateThreshold m)
    {P : FreePath F} {u : ℝ}
    (hr : (polyMergedThreshold B_base rawThreshold).Ready P u) :
    B_base.threshold.Ready P u :=
  fun e he => hr e (List.mem_append_left _ he)

theorem polyMergedThreshold_ready_raw
    {Q_base : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q_base ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (rawThreshold : RateThreshold m)
    {P : FreePath F} {u : ℝ}
    (hr : (polyMergedThreshold B_base rawThreshold).Ready P u) :
    rawThreshold.Ready P u :=
  fun e he => hr e (List.mem_append_right _ he)

private def polyFormulaRestrict {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C} {D D' : Set ℂ}
    (V : FormulaEvaluation E f D) (h : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains a ha := h.trans (V.atom_domains a ha)
  jet := V.jet
  local_formula z hz := V.local_formula z (h hz)

/-- Transport `UniformBackgroundTransition` from `B_base` to `M.evaluateOverlay hMO E_base`. -/
def polyBackgroundTransitionOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    {S Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare S).Refines Q_base)
    (ι : Type) (A_base : ControlledPacketTests F b Q_base ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_thresh : RateThreshold m)
    {C0 : ℝ} (hC0 : B_base.constant ≤ C0)
    (hReady : ∀ (i : ι) (z : ℂ),
      H_thresh.Ready (A_base.test i).path z.re →
        B_base.threshold.Ready (A_base.test i).path z.re)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (S.overlay Q_base).transitions) (hmt : t.Matches sign j 0) :
    let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
    let href := PacketRequest.overlay_refines_right ((M.refines S).trans hMO)
    UniformBackgroundTransition
      (A_base.weaken href rfl)
      (fun i => M.evaluateOverlay hMO (E_base i))
      l sign j t.budget H_thresh C0 :=
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let href := PacketRequest.overlay_refines_right ((M.refines S).trans hMO)
  let T_bg := B_base.background_transition l sign j t (href.2.2.2.2.2.2.1 t ht) hmt
  { truncation := T_bg.truncation
    truncation_terms := T_bg.truncation_terms
    cutoff_positive := T_bg.cutoff_positive
    evaluation := fun i =>
      polyFormulaEvaluationOfBase A evalMap p hMO (E_base i)
        (polyIsNonRawFormula_backgroundTransition A p l sign j
          T_bg.truncation.terms.toList)
        (polyToBaseFormula_backgroundTransition A p l sign j
          T_bg.truncation.terms.toList)
        ((T_bg.evaluation i).restrict (fun z hz => ⟨(A_base.test i).weaken_fringe_subset href hz.1, hz.2.1, hReady i z hz.2.2⟩))
    estimate := fun i word hw z hz =>
      (T_bg.estimate i word (href.2.2.1 hw) z ⟨(A_base.test i).weaken_fringe_subset href hz.1, hz.2.1, hReady i z hz.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hC0 (Real.exp_nonneg _))
    zero_child := fun i h word hw z hz =>
      T_bg.zero_child i h word (href.2.2.1 hw) z ⟨(A_base.test i).weaken_fringe_subset href hz.1, hz.2.1, hReady i z hz.2.2⟩ }

/-- The selected background representative is available at its actual use
in the evaluation window. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem polyControlOverlay_backgroundDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R Q_base : PacketRequest m n k b)
    {T : PacketTest F n b ((polyControlPlan A p D R).working.overlay Q_base)}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    {z : ℂ} (hw : T.InWindow E.coverageThreshold z.re)
    (demand : T.BackgroundDemandAt ((polyControlPlan A p D R).working.overlay Q_base) l sign ⟨j.castSucc, α⟩ z) :
    z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
  obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := demand
  have h := (E.coverAtOfWindow hw).2 v hv l hb ho hz
  rw [hs, he] at h
  exact h

/-- Raw and background source objects have their evaluations on the corresponding
admitted source region. Source: 03-separation.tex:91–147,174–205 and
04-calculus.tex:95–109,245–313,407–415. -/
theorem polyControlOverlay_requestedSourceDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R Q_base : PacketRequest m n k b)
    {T : PacketTest F n b ((polyControlPlan A p D R).working.overlay Q_base)}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (polyOrdinaryTerminalCore A p))
    (requested : RequestedSourceObject
      ((polyControlPlan A p D R).working.overlay Q_base) sign j a) :
    T.sourceRegion E.coverageThreshold sign j a ⊆ a.domain E := by
  intro z hz
  rcases requested with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact (E.coverAtOfWindow hz.1.2).1 sign _ hz.2
  · exact hz.1.1.1
  · exact polyControlOverlay_backgroundDomain A p D R Q_base E sign j α l hz.1.2 hz.2

/-- Whether input index `e` appears syntactically in `q : PacketPolynomial s`. -/
def _root_.Hilbert16.Blueprint.PacketPolynomial.UsesInput {s : ℕ} (e : Fin s) :
    PacketPolynomial s → Prop
  | .constant _ => False
  | .input e' => e = e'
  | .add f g => f.UsesInput e ∨ g.UsesInput e
  | .mul f g => f.UsesInput e ∨ g.UsesInput e

/-- Recursive evaluation of `(polyRawFamily A q).raw sign ⟨d, π⟩` on a
single domain `D_room` from input evaluations supplied on all prefixes `β` in
`polyRawSourcePrefixes A sign q d π`. -/
def polyRawScopedEval (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1))
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    (D_room : Set ℂ) (L : Tag) (P : Space d.val → Prop)
    (E_in : ∀ (e : Fin s) (β : Space d.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨d, β⟩) D_room T.input)
    (hL : ∀ (e : Fin s) (β : Space d.val) (hβ : P β), (E_in e β hβ).lift = L) :
    (q : PacketPolynomial s) → (π : Space d.val) →
    (∀ β ∈ polyRawSourcePrefixes A sign q d π, P β) →
    Σ' (Eval : LiftedEvaluation ((polyRawFamily A q).raw sign ⟨d, π⟩) D_room T.input),
      Eval.lift = L
  | .constant c, π, hπ =>
      have hπ0 : P π := hπ π (Finset.mem_singleton_self π)
      ⟨liftedEvaluation_restrict
        (polyRawConst_liftedEvaluation (A := A) c sign ⟨d, π⟩ (fun _ => D_room)
          (fun e => E_in e π hπ0) L (fun e => hL e π hπ0))
        (Set.subset_iInter fun _ => Set.Subset.rfl), rfl⟩
  | .input e, π, hπ =>
      have hπ0 : P π := hπ π (Finset.mem_singleton_self π)
      ⟨liftedEvaluation_restrict
        (polyRawEval_input_liftedEvaluation (A := A) e sign ⟨d, π⟩ (fun _ => D_room)
          (fun e' => E_in e' π hπ0) L (fun e' => hL e' π hπ0))
        (Set.subset_iInter fun _ => Set.Subset.rfl), rfl⟩
  | .add f g, π, hπ =>
      let Rf := polyRawScopedEval A sign d T D_room L P E_in hL f π
        (fun β hβ => hπ β (Finset.mem_union_left _ hβ))
      let Rg := polyRawScopedEval A sign d T D_room L P E_in hL g π
        (fun β hβ => hπ β (Finset.mem_union_right _ hβ))
      ⟨liftedEvaluation_restrict
        (liftedAdd_liftedEvaluation (T := T)
          ((polyRawFamily A f).raw sign ⟨d, π⟩)
          ((polyRawFamily A g).raw sign ⟨d, π⟩)
          D_room D_room Rf.1 Rg.1 (Rf.2.trans Rg.2.symm))
        (Set.subset_inter Set.Subset.rfl Set.Subset.rfl), Rf.2⟩
  | .mul f g, π, hπ =>
      let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
        polyRawScopedEval A sign d T D_room L P E_in hL f fib.val.1
          (fun β hβ => hπ β (Finset.mem_biUnion.mpr
            ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
      let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
        polyRawScopedEval A sign d T D_room L P E_in hL g fib.val.2
          (fun β hβ => hπ β (Finset.mem_biUnion.mpr
            ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
      ⟨rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g) sign d π
        D_room T.input L (fun fib => (left fib).1) (fun fib => (right fib).1)
        (fun fib => (left fib).2) (fun fib => (right fib).2), rfl⟩

/-- Recursive log-jet bound for `polyRawScopedEval`, requiring input bounds only
at active inputs `q.UsesInput e`, source prefixes `P β`, and sublists `u.Sublist W`,
with fiber cardinalities bounded by `polyMaxFiberCard A sign q d π ≤ Nf`. -/
theorem polyRawScopedEval_jet_logLe (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1))
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    (D_room : Set ℂ) (L : Tag) (P : Space d.val → Prop)
    (E_in : ∀ (e : Fin s) (β : Space d.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨d, β⟩) D_room T.input)
    (hL : ∀ (e : Fin s) (β : Space d.val) (hβ : P β), (E_in e β hβ).lift = L)
    (Blin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Blin) (hNf0 : 0 ≤ Nf)
    (z : ℂ) (hz : z ∈ D_room)
    (W : List (ComplexDerivativeSlot (n + k)))
    (q : PacketPolynomial s)
    (hBin : ∀ (e : Fin s), q.UsesInput e → ∀ (β : Space d.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist W → logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin) :
    ∀ (π : Space d.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q d π, P β),
      (polyMaxFiberCard A sign q d π : ℝ) ≤ Nf →
      ∀ (w : List (ComplexDerivativeSlot (n + k))),
      w.Sublist W → w.length ≤ K →
      logPlusNorm ((polyRawScopedEval A sign d T D_room L P E_in hL q π hπ).1.jet w z) ≤
        polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) q := by
  induction q with
  | constant c =>
    intro π hπ _ w _ _
    have hjet : (polyRawScopedEval A sign d T D_room L P E_in hL (.constant c) π hπ).1.jet w z =
        (if w = [] then (if π = 0 then c else 0) else 0) := rfl
    have hz0 : logPlusNorm (0 : ℂ) = 0 := by
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hjet]
    simp only [polyRawLogBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hπ0 : π = 0
      · simp [hπ0]
      · simp [hπ0, hz0, logPlusNorm_nonneg c]
    · simp [hnil, hz0, logPlusNorm_nonneg c]
  | input e =>
    intro π hπ _ w hsubW _
    have hjet : (polyRawScopedEval A sign d T D_room L P E_in hL (.input e) π hπ).1.jet w z =
        (E_in e π (hπ π (Finset.mem_singleton_self π))).jet w z := rfl
    rw [hjet]
    simp only [polyRawLogBound]
    exact hBin e rfl π (hπ π (Finset.mem_singleton_self π)) w hsubW
  | add f g ihf ihg =>
    intro π hπ hNf w hsubW hw
    have hf_in : ∀ e, f.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inl he)
    have hg_in : ∀ e, g.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inr he)
    have hf_Nf : (polyMaxFiberCard A sign f d π : ℝ) ≤ Nf :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans hNf
    have hg_Nf : (polyMaxFiberCard A sign g d π : ℝ) ≤ Nf :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans hNf
    have hadd : (polyRawScopedEval A sign d T D_room L P E_in hL (.add f g) π hπ).1.jet w z =
        (polyRawScopedEval A sign d T D_room L P E_in hL f π
          (fun β hβ => hπ β (Finset.mem_union_left _ hβ))).1.jet w z +
        (polyRawScopedEval A sign d T D_room L P E_in hL g π
          (fun β hβ => hπ β (Finset.mem_union_right _ hβ))).1.jet w z := rfl
    rw [hadd]
    simp only [polyRawLogBound]
    have h1 := logPlusNorm_add_le
      ((polyRawScopedEval A sign d T D_room L P E_in hL f π
        (fun β hβ => hπ β (Finset.mem_union_left _ hβ))).1.jet w z)
      ((polyRawScopedEval A sign d T D_room L P E_in hL g π
        (fun β hβ => hπ β (Finset.mem_union_right _ hβ))).1.jet w z)
    have h2 := ihf hf_in π (fun β hβ => hπ β (Finset.mem_union_left _ hβ)) hf_Nf w hsubW hw
    have h3 := ihg hg_in π (fun β hβ => hπ β (Finset.mem_union_right _ hβ)) hg_Nf w hsubW hw
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 g
    have hmax : max
        (logPlusNorm ((polyRawScopedEval A sign d T D_room L P E_in hL f π
          (fun β hβ => hπ β (Finset.mem_union_left _ hβ))).1.jet w z))
        (logPlusNorm ((polyRawScopedEval A sign d T D_room L P E_in hL g π
          (fun β hβ => hπ β (Finset.mem_union_right _ hβ))).1.jet w z)) ≤
        polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
          polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g :=
      max_le (le_add_of_le_of_nonneg h2 hBg) (le_add_of_nonneg_of_le hBf h3)
    linarith
  | mul f g ihf ihg =>
    intro π hπ hNf w hsubW hw
    have hf_in : ∀ e, f.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inl he)
    have hg_in : ∀ e, g.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inr he)
    let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
      polyRawScopedEval A sign d T D_room L P E_in hL f fib.val.1
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
    let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
      polyRawScopedEval A sign d T D_room L P E_in hL g fib.val.2
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
    have hmul : (polyRawScopedEval A sign d T D_room L P E_in hL (.mul f g) π hπ).1.jet w z =
        (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g) sign d π
          D_room T.input L (fun fib => (left fib).1) (fun fib => (right fib).1)
          (fun fib => (left fib).2) (fun fib => (right fib).2)).jet w z := rfl
    have hle := rawProductEvaluation_jet_logLe (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign d π D_room T.input L
      (fun fib => (left fib).1) (fun fib => (right fib).1)
      (fun fib => (left fib).2) (fun fib => (right fib).2) w z hz
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 g
    let S_fib := rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign d π
    have hfib_f : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π,
        (polyMaxFiberCard A sign f d fib.val.1 : ℝ) ≤ Nf := by
      intro fib
      have hsup : polyMaxFiberCard A sign f d fib.val.1 ≤
          S_fib.sup (fun fib' =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) :=
        (le_max_left _ _).trans
          (Finset.le_sup (f := fun fib' : Space d.val × Space d.val =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) fib.property)
      have hmax : polyMaxFiberCard A sign f d fib.val.1 ≤
          polyMaxFiberCard A sign (.mul f g) d π :=
        hsup.trans (le_max_right _ _)
      exact (Nat.cast_le.mpr hmax).trans hNf
    have hfib_g : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π,
        (polyMaxFiberCard A sign g d fib.val.2 : ℝ) ≤ Nf := by
      intro fib
      have hsup : polyMaxFiberCard A sign g d fib.val.2 ≤
          S_fib.sup (fun fib' =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) :=
        (le_max_right _ _).trans
          (Finset.le_sup (f := fun fib' : Space d.val × Space d.val =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) fib.property)
      have hmax : polyMaxFiberCard A sign g d fib.val.2 ≤
          polyMaxFiberCard A sign (.mul f g) d π :=
        hsup.trans (le_max_right _ _)
      exact (Nat.cast_le.mpr hmax).trans hNf
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π)
        (qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        logPlusNorm ((left fib).1.jet qp.1 z) + logPlusNorm ((right fib).1.jet qp.2 z) ≤
          polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
            polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      have hsub1 : qp.1.Sublist W := ((wordSplits_sublist w qp hq).1).trans hsubW
      have hsub2 : qp.2.Sublist W := ((wordSplits_sublist w qp hq).2).trans hsubW
      exact add_le_add
        (ihf hf_in fib.val.1 _ (hfib_f fib) qp.1 hsub1 h1)
        (ihg hg_in fib.val.2 _ (hfib_g fib) qp.2 hsub2 h2)
    have hlenW : (((wordSplits w).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      rw [wordSplits_card]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π,
        ((wordSplits w).length : ℝ) * Real.log 2 +
          ((wordSplits w).map fun qp =>
            logPlusNorm ((left fib).1.jet qp.1 z) + logPlusNorm ((right fib).1.jet qp.2 z)).sum ≤
        ((2 ^ K : ℕ) : ℝ) * Real.log 2 +
          ((2 ^ K : ℕ) : ℝ) *
            (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
              polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hlenEq : ((((wordSplits w).map fun qp =>
          logPlusNorm ((left fib).1.jet qp.1 z) +
            logPlusNorm ((right fib).1.jet qp.2 z)).length : ℕ) : ℝ) =
          (((wordSplits w).length : ℕ) : ℝ) := by
        rw [List.length_map]
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      rw [hlenEq] at hsum
      have hsplit : ((wordSplits w).length : ℝ) * Real.log 2 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlenW real_log_two_nonneg
      have hmap : ((wordSplits w).map fun qp =>
            logPlusNorm ((left fib).1.jet qp.1 z) + logPlusNorm ((right fib).1.jet qp.2 z)).sum ≤
          ((2 ^ K : ℕ) : ℝ) *
            (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
              polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        hsum.trans (mul_le_mul_of_nonneg_right hlenW (add_nonneg hBf hBg))
      exact add_le_add hsplit hmap
    have houter : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign d π)),
          (((wordSplits w).length : ℝ) * Real.log 2 +
            ((wordSplits w).map fun qp =>
              logPlusNorm ((left fib).1.jet qp.1 z) +
                logPlusNorm ((right fib).1.jet qp.2 z)).sum) ≤
        ((Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign d π)).card : ℝ) *
          (((2 ^ K : ℕ) : ℝ) * Real.log 2 +
            ((2 ^ K : ℕ) : ℝ) *
              (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
                polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign d π))) => hinner fib)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hcardU : (((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign d π)).card : ℕ) : ℝ) ≤ Nf := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact (Nat.cast_le.mpr (le_max_left _ _)).trans hNf
    have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 +
        ((2 ^ K : ℕ) : ℝ) *
          (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
            polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
      add_nonneg (mul_nonneg hNs0 real_log_two_nonneg)
        (mul_nonneg hNs0 (add_nonneg hBf hBg))
    have hlead : ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign d π)).card : ℝ) * Real.log 2 ≤ Nf * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcardU real_log_two_nonneg
    have hrest := houter.trans (mul_le_mul_of_nonneg_right hcardU hC0)
    rw [hmul]
    simp only [polyRawLogBound]
    exact hle.trans (add_le_add hlead hrest)

/-- Output polynomial constant absorbing all recursive addition and convolution
factors for input bound `C_in`, label set `L`, and derivative set `W`. -/
def polyOutputRawConst (A : PacketTuple C s) (p : PacketPolynomial s)
    (L : Finset (Bool × PacketLabel m))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (C_in : ℝ) : ℝ :=
  let Nf : ℝ := (polyRequestMaxFiberCard A p L : ℝ)
  let Ns : ℝ := ((2 ^ (W.sup List.length) : ℕ) : ℝ)
  polyRawLogCoeff₁ (max 0 C_in) Nf Ns p + polyRawLogCoeff₀ (max 0 C_in) 0 Nf Ns p

theorem polyOutputRawConst_nonneg (A : PacketTuple C s) (p : PacketPolynomial s)
    (L : Finset (Bool × PacketLabel m))
    (W : Finset (List (ComplexDerivativeSlot (n + k)))) (C_in : ℝ) :
    0 ≤ polyOutputRawConst A p L W C_in :=
  add_nonneg
    (polyRawLogCoeff₁_nonneg _ _ _ (le_max_left 0 C_in) (Nat.cast_nonneg _) (Nat.cast_nonneg _) p)
    (polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) p)

section ScopedPolynomialRoom

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
  (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare W).Refines Q)
  {T : PacketTest F n b Q} (E : PacketEvaluation C T)

/-- The input evaluations on the common finite preparation use the original
chart and the same independent variables.
Source: 04-calculus.tex:46–77,95–109,245–313. -/
abbrev polyOperandEvaluation (e : Fin s) :=
  let R := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  let P := commonSourcePreparation { A with evaluationMap := evalMap } R
  (evalMap e).evaluateOverlay ((P.source e).trans hMO) E

/-- The subpolynomials are evaluated together on the open intersection of
the operand domains for this sign and band.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
def polyOperandBand (sign : Bool) (j : Fin m) : Set ℂ :=
  let R := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  (T.geometry.room sign j).domain ∩
    ⋂ e : Fin s, ⋂ label ∈ R.labels,
      if label.1 = sign ∧ label.2.1 = j.castSucc then
        (polyOperandEvaluation A evalMap p W Q hMO E e).domain label.1 label.2
      else Set.univ

/-- A path derivative can be taken in this finite intersection.
Source: 04-calculus.tex:101–109,245–313,407–429. -/
theorem polyOperandBand_open (sign : Bool) (j : Fin m) :
    IsOpen (polyOperandBand A evalMap p W Q hMO E sign j) := by
  refine (T.geometry.room sign j).isOpen_domain.inter (isOpen_iInter_of_finite fun e => ?_)
  apply isOpen_biInter_finset
  intro label _
  split
  · exact (polyOperandEvaluation A evalMap p W Q hMO E e).domain_open _ _
  · exact isOpen_univ

/-- Project any one of the prepared input occurrences.
Source: 04-calculus.tex:95–109,245–313. -/
theorem polyOperandBand_subset (sign : Bool) (j : Fin m) (e : Fin s) (β : Space j.val)
    (hβ : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels) :
    polyOperandBand A evalMap p W Q hMO E sign j ⊆
      (polyOperandEvaluation A evalMap p W Q hMO E e).domain sign ⟨j.castSucc, β⟩ := by
  intro z hz
  have h := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 e) _) hβ
  simpa using h

/-- The selected operands are read at the main occurrences of this preparation.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
def PolyOperandReadsAt (z : ℂ) : Prop :=
  ∀ (e : Fin s) sign α, T.MainDemandAt
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)) sign α z →
    z ∈ (polyOperandEvaluation A evalMap p W Q hMO E e).domain sign α

/-- Each operand's own window suffices to supply its actual reads.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOperandReadsOfWindow {z : ℂ}
    (paid : ∀ e : Fin s,
      let U := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
      T.workingAnchor - U.backstep ≤ z.re ∧
        (polyOperandEvaluation A evalMap p W Q hMO E e).coverageThreshold.Ready T.path z.re) :
    PolyOperandReadsAt A evalMap p W Q hMO E z := by
  intro e sign α use
  let S := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  let P := commonSourcePreparation { A with evaluationMap := evalMap } S
  have href : (S.overlay Q).Refines Q := PacketRequest.overlay_refines_right (P.refines.trans hMO)
  have he : T.workingAnchor - Q.backstep ≤ z.re :=
    (sub_le_sub_left (P.refines.trans hMO).2.2.2.2.2.2.2.2.2.2.1 _).trans (paid e).1
  exact ((polyOperandEvaluation A evalMap p W Q hMO E e).coverAtOfWindow
    (z := z) ⟨he, (paid e).2⟩).1 sign α (mainDemandAt_same_backstep T href rfl use)

/-- The common representative domain contains every below-side point
at which the original family covers these input labels.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOperandBand_mem (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).belowSide)
    (covered : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    z ∈ polyOperandBand A evalMap p W Q hMO E sign j := by
  refine ⟨hz.1, Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun label =>
    Set.mem_iInter.mpr fun hl => ?_⟩
  rcases label with ⟨s', d, β⟩
  split
  · rename_i h
    change s' = sign ∧ d = j.castSucc at h
    obtain ⟨hs, hd⟩ := h
    subst s' d
    exact covered e sign _ (Or.inl ⟨j, β, rfl, hl, hz⟩)
  · exact Set.mem_univ _

/-- The nonterminal children on an incoming fringe are below the next side,
so the same selected reads supply all their input domains.
Source: 02-flags.tex:581–634 and 03-separation.tex:115–147. -/
theorem polyOperandBand_next (t : TransitionRequest m) (h : t.band.val + 1 < m)
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (covered : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    z ∈ polyOperandBand A evalMap p W Q hMO E t.sign ⟨t.band.val + 1, h⟩ :=
  polyOperandBand_mem A evalMap p W Q hMO E _ _
    (displayedUse_belowSide T
      ⟨t.sign, PacketLabel.child t.band t.prefixValues 0, none, t.band, .fringe⟩
      ⟨t.band.val + 1, h⟩ rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz) covered

end ScopedPolynomialRoom

/-- Output polynomial `raw_safe_growth` proved from input evaluation safe growth
and `1 ≤ scale`. -/
theorem polyOutputSafeGrowthOfInput (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (C_in : ℝ)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ ((polyControlPlan A p D R).working.overlay Q_base).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ ((polyControlPlan A p D R).working.overlay Q_base).derivatives)
    (z : ℂ) (hz : z ∈ (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j))
    (hout : z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain sign ⟨j.castSucc, α⟩)
    (hscale1 : 1 ≤ ((T_base.geometry.determination sign j).scale j z).re)
    (hIn :
      let S := (polyControlPlan A p D R).working
      let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
      let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
      ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space j.val),
        (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels →
        ∀ (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
        logPlusNorm ((((evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base).raw
          sign ⟨j.castSucc, β⟩).jet u z) ≤
          C_in * ((T_base.geometry.determination sign j).scale j z).re) :
    let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
    let S := (polyControlPlan A p D R).working
    let E_poly := M.evaluateOverlay hMO E_base
    logPlusNorm ((E_poly.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      polyOutputRawConst A p (S.overlay Q_base).labels (S.overlay Q_base).derivatives C_in *
        ((T_base.geometry.determination sign j).scale j z).re := by
  dsimp only
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := (polyControlPlan A p D R).working
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := M.evaluateOverlay hMO E_base
  let D_room := (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (fun _ hz => polyOperandBand_subset A evalMap p S Q_base hMO E_base sign j e β hβ hz)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  have hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := by
    intro β hβ
    have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p S := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(sign, ⟨j.castSucc, α⟩), hmem, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    exact Finset.mem_union_right _
      (polySourceLabels_mono A p (polyTransitionClosure_refines A p S).1 hsource)
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  have hz_poly : z ∈ E_poly.domain sign ⟨j.castSucc, α⟩ :=
    hout
  have hagree : (E_poly.raw sign ⟨j.castSucc, α⟩).jet word z = E_scoped.1.jet word z :=
    liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
      hElift rfl z hz_poly hz word
  rw [hagree]
  let S_scale := ((T_base.geometry.determination sign j).scale j z).re
  have hS0 : 0 ≤ S_scale := by linarith
  let C_in' := max 0 C_in
  have hCin0 : 0 ≤ C_in' := le_max_left 0 C_in
  have hCin_le : C_in ≤ C_in' := le_max_right 0 C_in
  let Blin := C_in' * S_scale
  have hBin0 : 0 ≤ Blin := mul_nonneg hCin0 hS0
  let Nf : ℝ := (polyRequestMaxFiberCard A p (S.overlay Q_base).labels : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  have hNf : (polyMaxFiberCard A sign p j.castSucc α : ℝ) ≤ Nf :=
    Nat.cast_le.mpr (polyMaxFiberCard_le_request A p hmem)
  let K : ℕ := (S.overlay Q_base).derivatives.sup List.length
  have hwK : word.length ≤ K := Finset.le_sup hw
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  have hBin : ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space j.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word → logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin := by
    intro e he β hβ u hsub
    exact (hIn e he β hβ u hsub).trans (mul_le_mul_of_nonneg_right hCin_le hS0)
  have hlogLe := polyRawScopedEval_jet_logLe A sign j.castSucc T_base D_room L P E_in hL
    Blin Nf K hBin0 hNf0 z hz word p hBin α hα hNf word (List.Sublist.refl word) hwK
  have haff := polyRawLogBound_affine Blin C_in' 0 Nf Ns S_scale hNf0 hNs0
    (by linarith) p
  have hco0 : 0 ≤ polyRawLogCoeff₀ C_in' 0 Nf Ns p :=
    polyRawLogCoeff₀_nonneg C_in' 0 Nf Ns le_rfl hNf0 hNs0 p
  have hC0_scale : polyRawLogCoeff₀ C_in' 0 Nf Ns p ≤
      polyRawLogCoeff₀ C_in' 0 Nf Ns p * S_scale :=
    le_mul_of_one_le_right hco0 hscale1
  calc logPlusNorm (E_scoped.1.jet word z)
      ≤ polyRawLogBound Blin Nf Ns p := hlogLe
    _ ≤ polyRawLogCoeff₁ C_in' Nf Ns p * S_scale + polyRawLogCoeff₀ C_in' 0 Nf Ns p := haff
    _ ≤ polyRawLogCoeff₁ C_in' Nf Ns p * S_scale + polyRawLogCoeff₀ C_in' 0 Nf Ns p * S_scale :=
      add_le_add le_rfl hC0_scale
    _ = polyOutputRawConst A p (S.overlay Q_base).labels (S.overlay Q_base).derivatives C_in * S_scale := by
      unfold polyOutputRawConst
      ring

/-- `T.input` is `ℝ`-differentiable at every point of `(T.geometry.room sign j).domain`. -/
private theorem packetTest_input_differentiableAt {W_req : PacketRequest m n k b}
    (T : PacketTest F n b W_req) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℝ T.input z := by
  have ho : DifferentiableAt ℝ T.ordinary.value z :=
    (T.ordinary.holomorphic z (T.room_ordinary_range hz).1).differentiableAt.restrictScalars ℝ
  have hf : DifferentiableAt ℝ T.path.freeLog z :=
    (T.path.freeLog_analytic z (T.geometry.path_domain sign j hz)).differentiableAt.restrictScalars ℝ
  rw [differentiableAt_pi] at ho hf ⊢
  intro idx
  refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
  · simpa only [PacketTest.input, Fin.append_left] using ho i
  · have hexp : DifferentiableAt ℝ Complex.exp (T.path.freeLog z i) :=
      analyticAt_cexp.differentiableAt.restrictScalars ℝ
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using hexp.comp z (hf i)

/-- A representative on an open portion of the band gives a differentiable
jet along the test there. Source: 04-calculus.tex:101–109,407–429. -/
private theorem liftedEvaluation_jet_differentiableAt {W_req : PacketRequest m n k b}
    (T : PacketTest F n b W_req) (sign : Bool) (j : Fin m)
    {g : LiftedFunction Tag (n + k)} {D_set : Set ℂ}
    (V : LiftedEvaluation g D_set T.input)
    (hopen : IsOpen D_set) (hroom : D_set ⊆ (T.geometry.room sign j).domain)
    {z : ℂ} (hz : z ∈ D_set)
    (word : List (ComplexDerivativeSlot (n + k))) :
    DifferentiableAt ℝ (V.jet word) z := by
  obtain ⟨W, r, hWopen, hzW, _, hrep⟩ := V.locally_represented z hz
  have heq : V.jet word =ᶠ[𝓝 z] (fun w => complexIndependentJet word (g.value r) (T.input w)) := by
    filter_upwards [(hWopen.inter hopen).mem_nhds ⟨hzW, hz⟩]
      with w hw
    exact (hrep w ⟨hw.1, hw.2⟩).2 word
  have hdiff_jet : DifferentiableAt ℝ (complexIndependentJet word (g.value r)) (T.input z) :=
    smooth_jets_differentiable (g.value r) (g.domain r) (g.domain_open r) (g.smooth r)
      word (T.input z) (hrep z ⟨hzW, hz⟩).1
  exact (hdiff_jet.comp z (packetTest_input_differentiableAt T sign j (hroom hz))).congr_of_eventuallyEq heq

/-- Pointwise/local congruence of `liftedDefect` on an open set `U` when all jets agree on `U`. -/
private theorem liftedDefect_congr_on_open {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input : ℂ → ComplexSpace d}
    (V₁ : LiftedEvaluation g₁ D₁ input) (V₂ : LiftedEvaluation g₂ D₂ input)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ (u : List (ComplexDerivativeSlot d)), ∀ w ∈ U, V₁.jet u w = V₂.jet u w)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect V₁ word direction z = liftedDefect V₂ word direction z := by
  cases direction with
  | independent m₀ =>
    change V₁.jet ((m₀, true) :: word) z - Complex.I * V₁.jet ((m₀, false) :: word) z =
      V₂.jet ((m₀, true) :: word) z - Complex.I * V₂.jet ((m₀, false) :: word) z
    rw [hjet _ z hz, hjet _ z hz]
  | path =>
    have heq : V₁.jet word =ᶠ[𝓝 z] V₂.jet word := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hjet word w hw
    change fderiv ℝ (V₁.jet word) z Complex.I - Complex.I * fderiv ℝ (V₁.jet word) z 1 =
      fderiv ℝ (V₂.jet word) z Complex.I - Complex.I * fderiv ℝ (V₂.jet word) z 1
    rw [heq.fderiv_eq]

/-- Pointwise jet expansion of `rawProductEvaluation` as a finite sum over
`RawProductIndex` and `wordSplits`. -/
theorem rawProductEvaluation_jet_eq
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (lift : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = lift) (hright : ∀ p, (right p).lift = lift)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D) :
    (rawProductEvaluation A B sign d μ D input lift left right hleft hright).jet w z =
      ∑ p : RawProductIndex A B sign d μ,
        (((wordSplits w).map fun q =>
          (left p).jet q.1 z * (right p).jet q.2 z).sum) := by
  classical
  set E := rawProductEvaluation A B sign d μ D input lift left right hleft hright with hE
  have hElift : E.lift = lift := rfl
  obtain ⟨W, R, _, hzW, htagR, hrepR⟩ := E.locally_represented z hz
  obtain ⟨hzdom, hjetR⟩ := hrepR z ⟨hzW, hz⟩
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y with hFdef
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y with hGdef
  have hval : RawProductRepresentative.value R
      = fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hRopen : IsOpen R.domain := R.domain_open
  have hzdomR : input z ∈ R.domain := hzdom
  have hRlift : R.lift = E.lift := htagR
  have hFsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (F p) R.domain := by
    intro p
    exact (((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).1))
  have hGsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (G p) R.domain := by
    intro p
    exact (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).2))
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hFsmooth p) u y hy
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hGsmooth p) u y hy
  have hsum : ∀ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
      ∀ (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ
        (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p _ u y hy
    have hident : ∀ z ∈ R.domain, complexIndependentJet u (fun w => F p w * G p w) z
        = (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum) :=
      fun z hz => complexIndependentJet_mul_all_explicit u (F p) (G p) R.domain hRopen
        (hFdiff p) (hGdiff p) z hz
    have hdiff : DifferentiableAt ℝ (fun z => (((wordSplits u).map fun q =>
        complexIndependentJet q.1 (F p) z
        * complexIndependentJet q.2 (G p) z).sum)) y :=
      differentiableAt_list_sum_indexed (wordSplits u) (fun q =>
        (fun z => complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z)) y (by
        intro a _
        exact ((hFdiff p a.1 y hy).mul (hGdiff p a.2 y hy)))
    have hnear : (fun z => complexIndependentJet u (fun w => F p w * G p w) z)
        =ᶠ[𝓝 y] (fun z => (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum)) := by
      filter_upwards [hRopen.mem_nhds hy] with z hz using hident z hz
    exact hdiff.congr_of_eventuallyEq hnear
  have hident := complexIndependentJet_finsum
    (Finset.univ : Finset (RawProductIndex A B sign d μ))
    (fun p y => F p y * G p y) R.domain hRopen hsum w (input z) hzdomR
  have hagreeL : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (F p) (input z) = (left p).jet u z := by
    intro p u
    obtain ⟨WL, rL, _, hzWL, htagL, hrepL⟩ := (left p).locally_represented z hz
    obtain ⟨hzdomL, hjetL⟩ := hrepL z ⟨hzWL, hz⟩
    have hmemL : input z ∈ (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) :=
      ((R.mem_domain (input z)).mp hzdomR p).1
    have e1 : (left p).jet u z
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      hjetL u
    have e2 : complexIndependentJet u (F p) (input z)
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      representative_jet_eq _ ⟨R.left p, hmemL, (R.left_lift p).trans hRlift⟩
        ⟨rL, hzdomL, htagL.trans ((hleft p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hagreeR : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (G p) (input z) = (right p).jet u z := by
    intro p u
    obtain ⟨WR, rR, _, hzWR, htagR', hrepR'⟩ := (right p).locally_represented z hz
    obtain ⟨hzdomR', hjetR'⟩ := hrepR' z ⟨hzWR, hz⟩
    have hmemR : input z ∈ (B.raw sign ⟨d, p.val.2⟩).domain (R.right p) :=
      ((R.mem_domain (input z)).mp hzdomR p).2
    have e1 : (right p).jet u z
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      hjetR' u
    have e2 : complexIndependentJet u (G p) (input z)
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      representative_jet_eq _ ⟨R.right p, hmemR, (R.right_lift p).trans hRlift⟩
        ⟨rR, hzdomR', htagR'.trans ((hright p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hLHS : E.jet w z
      = complexIndependentJet w
        (fun y => ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)), F p y * G p y)
        (input z) := by
    have h : E.jet w z
        = complexIndependentJet w (RawProductRepresentative.value R) (input z) :=
      hjetR w
    rw [hval] at h
    exact h
  rw [hLHS, hident]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [complexIndependentJet_mul_all_explicit w (F p) (G p) R.domain hRopen
    (hFdiff p) (hGdiff p) (input z) hzdomR]
  simp only [hagreeL, hagreeR]

/-- Pointwise path Cauchy-Riemann operator `∂_y f(z) - i ∂_x f(z)`. -/
private noncomputable def pathDefectAt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1

private theorem pathDefectAt_const (c : ℂ) (z : ℂ) :
    pathDefectAt (fun _ => c) z = 0 := by
  simp [pathDefectAt]

private theorem pathDefectAt_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    pathDefectAt f z = pathDefectAt g z := by
  simp only [pathDefectAt, h.fderiv_eq]

private theorem pathDefectAt_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefectAt (fun w => f w + g w) z = pathDefectAt f z + pathDefectAt g z := by
  have hfd : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    fderiv_add hf hg
  simp only [pathDefectAt, hfd, add_apply]
  ring

private theorem pathDefectAt_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefectAt (fun w => f w * g w) z =
      pathDefectAt f z * g z + f z * pathDefectAt g z := by
  have hfd : fderiv ℝ (fun w => f w * g w) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    fderiv_mul hf hg
  simp only [pathDefectAt, hfd, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem differentiableAt_complex_list_sum {α : Type*} (L : List α) (F : α → ℂ → ℂ) {z : ℂ}
    (hdiff : ∀ s ∈ L, DifferentiableAt ℝ (F s) z) :
    DifferentiableAt ℝ (fun w => (L.map (fun s => F s w)).sum) z := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hdiff hd List.mem_cons_self).add
      (ih (fun s hs => hdiff s (List.mem_cons_of_mem hd hs)))

private theorem pathDefectAt_list_sum {α : Type*} (L : List α) (F : α → ℂ → ℂ) {z : ℂ}
    (hdiff : ∀ s ∈ L, DifferentiableAt ℝ (F s) z)
    (hzero : ∀ s ∈ L, pathDefectAt (F s) z = 0) :
    pathDefectAt (fun w => (L.map (fun s => F s w)).sum) z = 0 := by
  induction L with
  | nil =>
    simpa [List.map_nil, List.sum_nil] using pathDefectAt_const 0 z
  | cons hd tl ih =>
    have hhd_diff : DifferentiableAt ℝ (F hd) z := hdiff hd List.mem_cons_self
    have htl_diff : DifferentiableAt ℝ (fun w => (tl.map (fun s => F s w)).sum) z :=
      differentiableAt_complex_list_sum tl F (fun s hs => hdiff s (List.mem_cons_of_mem hd hs))
    simp only [List.map_cons, List.sum_cons]
    rw [pathDefectAt_add hhd_diff htl_diff,
      hzero hd List.mem_cons_self,
      ih (fun s hs => hdiff s (List.mem_cons_of_mem hd hs))
         (fun s hs => hzero s (List.mem_cons_of_mem hd hs)),
      add_zero]

private theorem pathDefectAt_finset_sum {α : Type*} (S : Finset α) (F : α → ℂ → ℂ) {z : ℂ}
    (hdiff : ∀ a ∈ S, DifferentiableAt ℝ (F a) z)
    (hzero : ∀ a ∈ S, pathDefectAt (F a) z = 0) :
    pathDefectAt (fun w => ∑ a ∈ S, F a w) z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using pathDefectAt_const 0 z
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (F a) z := hdiff a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun w => ∑ x ∈ s, F x w) z :=
      DifferentiableAt.fun_sum (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))
    have hcongr : (fun w => ∑ x ∈ insert a s, F x w) =ᶠ[𝓝 z]
        (fun w => F a w + ∑ x ∈ s, F x w) :=
      Filter.Eventually.of_forall (fun w => Finset.sum_insert ha)
    rw [pathDefectAt_congr hcongr, pathDefectAt_add ha_diff hs_diff,
      hzero a (Finset.mem_insert_self a s),
      ih (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))
         (fun x hx => hzero x (Finset.mem_insert_of_mem hx)),
      add_zero]

/-- Product rule for independent Cauchy-Riemann defects via `wordSplits`. -/
private theorem wordSplits_independent_defect_zero {d : ℕ}
    (J₁ J₂ : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) (m₀ : Fin d)
    (h₁ : ∀ s ∈ wordSplits word, J₁ ((m₀, true) :: s.1) - Complex.I * J₁ ((m₀, false) :: s.1) = 0)
    (h₂ : ∀ s ∈ wordSplits word, J₂ ((m₀, true) :: s.2) - Complex.I * J₂ ((m₀, false) :: s.2) = 0) :
    ((wordSplits ((m₀, true) :: word)).map (fun s => J₁ s.1 * J₂ s.2)).sum -
      Complex.I * ((wordSplits ((m₀, false) :: word)).map (fun s => J₁ s.1 * J₂ s.2)).sum = 0 := by
  simp only [wordSplits, List.map_append, List.sum_append, List.map_map]
  have hleft :
      ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, true) :: p.1, p.2))).sum -
        Complex.I * ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, false) :: p.1, p.2))).sum = 0 := by
    have hpoint : ∀ s ∈ wordSplits word,
        J₁ ((m₀, true) :: s.1) * J₂ s.2 - Complex.I * (J₁ ((m₀, false) :: s.1) * J₂ s.2) = 0 := by
      intro s hs
      calc J₁ ((m₀, true) :: s.1) * J₂ s.2 - Complex.I * (J₁ ((m₀, false) :: s.1) * J₂ s.2)
        _ = (J₁ ((m₀, true) :: s.1) - Complex.I * J₁ ((m₀, false) :: s.1)) * J₂ s.2 := by ring
        _ = 0 * J₂ s.2 := by rw [h₁ s hs]
        _ = 0 := zero_mul _
    clear h₁ h₂
    revert hpoint
    generalize wordSplits word = L
    intro hpoint
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      calc (J₁ ((m₀, true) :: hd.1) * J₂ hd.2 +
            (List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, true) :: p.1, p.2)) tl).sum) -
          Complex.I * (J₁ ((m₀, false) :: hd.1) * J₂ hd.2 +
            (List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, false) :: p.1, p.2)) tl).sum)
        _ = (J₁ ((m₀, true) :: hd.1) * J₂ hd.2 - Complex.I * (J₁ ((m₀, false) :: hd.1) * J₂ hd.2)) +
            (((List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, true) :: p.1, p.2)) tl).sum) -
            Complex.I * ((List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, false) :: p.1, p.2)) tl).sum)) := by ring
        _ = 0 + 0 := by
            rw [hpoint hd List.mem_cons_self,
              ih (fun s hs => hpoint s (List.mem_cons_of_mem hd hs))]
        _ = 0 := add_zero 0
  have hright :
      ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, true) :: p.2))).sum -
        Complex.I * ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, false) :: p.2))).sum = 0 := by
    have hpoint : ∀ s ∈ wordSplits word,
        J₁ s.1 * J₂ ((m₀, true) :: s.2) - Complex.I * (J₁ s.1 * J₂ ((m₀, false) :: s.2)) = 0 := by
      intro s hs
      calc J₁ s.1 * J₂ ((m₀, true) :: s.2) - Complex.I * (J₁ s.1 * J₂ ((m₀, false) :: s.2))
        _ = J₁ s.1 * (J₂ ((m₀, true) :: s.2) - Complex.I * J₂ ((m₀, false) :: s.2)) := by ring
        _ = J₁ s.1 * 0 := by rw [h₂ s hs]
        _ = 0 := mul_zero _
    clear h₁ h₂ hleft
    revert hpoint
    generalize wordSplits word = L
    intro hpoint
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      calc (J₁ hd.1 * J₂ ((m₀, true) :: hd.2) +
            (List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, true) :: p.2)) tl).sum) -
          Complex.I * (J₁ hd.1 * J₂ ((m₀, false) :: hd.2) +
            (List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, false) :: p.2)) tl).sum)
        _ = (J₁ hd.1 * J₂ ((m₀, true) :: hd.2) - Complex.I * (J₁ hd.1 * J₂ ((m₀, false) :: hd.2))) +
            (((List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, true) :: p.2)) tl).sum) -
            Complex.I * ((List.map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
              J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, false) :: p.2)) tl).sum)) := by ring
        _ = 0 + 0 := by
            rw [hpoint hd List.mem_cons_self,
              ih (fun s hs => hpoint s (List.mem_cons_of_mem hd hs))]
        _ = 0 := add_zero 0
  calc (((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, true) :: p.1, p.2))).sum +
        ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, true) :: p.2))).sum) -
      Complex.I * (((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, false) :: p.1, p.2))).sum +
        ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, false) :: p.2))).sum)
    _ = (((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, true) :: p.1, p.2))).sum -
        Complex.I * ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => ((m₀, false) :: p.1, p.2))).sum) +
        (((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, true) :: p.2))).sum -
        Complex.I * ((wordSplits word).map ((fun s : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
          J₁ s.1 * J₂ s.2) ∘ fun p => (p.1, (m₀, false) :: p.2))).sum) := by ring
    _ = 0 + 0 := by rw [hleft, hright]
    _ = 0 := add_zero 0

/-- Zero Cauchy-Riemann defects propagate through `rawProductEvaluation`. -/
private theorem rawProductEvaluation_defect_zero
    (A_raw B_raw : RawCoefficientFamily Tag m n k b)
    (sign : Bool) (j : Fin m) (μ : Space j.val)
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    {D_room : Set ℂ} (hopen : IsOpen D_room) (hroom : D_room ⊆ (T.geometry.room sign j).domain)
    (L : Tag)
    (left : ∀ p : RawProductIndex A_raw B_raw sign j.castSucc μ,
      LiftedEvaluation (A_raw.raw sign ⟨j.castSucc, p.val.1⟩) D_room T.input)
    (right : ∀ p : RawProductIndex A_raw B_raw sign j.castSucc μ,
      LiftedEvaluation (B_raw.raw sign ⟨j.castSucc, p.val.2⟩) D_room T.input)
    (hleft : ∀ p : RawProductIndex A_raw B_raw sign j.castSucc μ, (left p).lift = L)
    (hright : ∀ p : RawProductIndex A_raw B_raw sign j.castSucc μ, (right p).lift = L)
    (w : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (z : ℂ) (hz : z ∈ D_room)
    (hdf : ∀ fib : RawProductIndex A_raw B_raw sign j.castSucc μ,
      ∀ u, u.Sublist w → liftedDefect (left fib) u direction z = 0)
    (hdg : ∀ fib : RawProductIndex A_raw B_raw sign j.castSucc μ,
      ∀ u, u.Sublist w → liftedDefect (right fib) u direction z = 0) :
    liftedDefect
      (rawProductEvaluation A_raw B_raw sign j.castSucc μ
        D_room T.input L left right hleft hright)
      w direction z = 0 := by
  have hmul_jet : ∀ (u : List (ComplexDerivativeSlot (n + k))) (z' : ℂ),
      z' ∈ D_room →
      (rawProductEvaluation A_raw B_raw sign j.castSucc μ
        D_room T.input L left right hleft hright).jet u z' =
        ∑ fib : RawProductIndex A_raw B_raw sign j.castSucc μ,
          ((wordSplits u).map fun qp =>
            (left fib).jet qp.1 z' * (right fib).jet qp.2 z').sum :=
    fun u z' hz' => rawProductEvaluation_jet_eq (A := A_raw) (B := B_raw) sign j.castSucc μ
      D_room T.input L left right hleft hright u z' hz'
  cases direction with
  | independent m₀ =>
    change (rawProductEvaluation A_raw B_raw sign j.castSucc μ
        D_room T.input L left right hleft hright).jet ((m₀, true) :: w) z -
      Complex.I * (rawProductEvaluation A_raw B_raw sign j.castSucc μ
        D_room T.input L left right hleft hright).jet ((m₀, false) :: w) z = 0
    rw [hmul_jet ((m₀, true) :: w) z hz, hmul_jet ((m₀, false) :: w) z hz,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (fun fib _ => ?_)
    exact wordSplits_independent_defect_zero
      (fun u => (left fib).jet u z)
      (fun u => (right fib).jet u z)
      w m₀
      (fun qp hqp => hdf fib qp.1 (wordSplits_sublist w qp hqp).1)
      (fun qp hqp => hdg fib qp.2 (wordSplits_sublist w qp hqp).2)
  | path =>
    change pathDefectAt
      ((rawProductEvaluation A_raw B_raw sign j.castSucc μ
        D_room T.input L left right hleft hright).jet w) z = 0
    let S_univ : Finset (RawProductIndex A_raw B_raw sign j.castSucc μ) := Finset.univ
    let F_fib : RawProductIndex A_raw B_raw sign j.castSucc μ → ℂ → ℂ :=
      fun fib z' => ((wordSplits w).map fun qp =>
        (left fib).jet qp.1 z' * (right fib).jet qp.2 z').sum
    have heq : (rawProductEvaluation A_raw B_raw sign j.castSucc μ
        D_room T.input L left right hleft hright).jet w
        =ᶠ[𝓝 z] (fun z' => ∑ fib ∈ S_univ, F_fib fib z') := by
      filter_upwards [hopen.mem_nhds hz] with z' hz'
      exact hmul_jet w z' hz'
    rw [pathDefectAt_congr heq]
    refine pathDefectAt_finset_sum S_univ F_fib
      (fun fib _ => ?_) (fun fib _ => ?_)
    · exact differentiableAt_complex_list_sum (wordSplits w)
        (fun qp z' => (left fib).jet qp.1 z' * (right fib).jet qp.2 z')
        (fun qp _ =>
          (liftedEvaluation_jet_differentiableAt T sign j
            (left fib) hopen hroom hz qp.1).mul
          (liftedEvaluation_jet_differentiableAt T sign j
            (right fib) hopen hroom hz qp.2))
    · refine pathDefectAt_list_sum (wordSplits w)
        (fun qp z' => (left fib).jet qp.1 z' * (right fib).jet qp.2 z')
        (fun qp _ =>
          (liftedEvaluation_jet_differentiableAt T sign j
            (left fib) hopen hroom hz qp.1).mul
          (liftedEvaluation_jet_differentiableAt T sign j
            (right fib) hopen hroom hz qp.2))
        (fun qp hqp => ?_)
      have hdiff₁ : DifferentiableAt ℝ ((left fib).jet qp.1) z :=
        liftedEvaluation_jet_differentiableAt T sign j (left fib) hopen hroom hz qp.1
      have hdiff₂ : DifferentiableAt ℝ ((right fib).jet qp.2) z :=
        liftedEvaluation_jet_differentiableAt T sign j (right fib) hopen hroom hz qp.2
      rw [pathDefectAt_mul hdiff₁ hdiff₂]
      have h1 : pathDefectAt ((left fib).jet qp.1) z = 0 :=
        hdf fib qp.1 (wordSplits_sublist w qp hqp).1
      have h2 : pathDefectAt ((right fib).jet qp.2) z = 0 :=
        hdg fib qp.2 (wordSplits_sublist w qp hqp).2
      rw [h1, h2, zero_mul, mul_zero, add_zero]

/-- Recursive propagation of zero Cauchy-Riemann defects through `polyRawScopedEval`,
requiring input defect vanishing only at active inputs `q.UsesInput e`, source
prefixes `P β`, and sublists `u.Sublist W`. -/
theorem polyRawScopedEval_defect_zero (A : PacketTuple C s) (sign : Bool) (j : Fin m)
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    {D_room : Set ℂ} (hopen : IsOpen D_room) (hroom : D_room ⊆ (T.geometry.room sign j).domain)
    (L : Tag) (P : Space j.val → Prop)
    (E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T.input)
    (hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L)
    (z : ℂ) (hz : z ∈ D_room)
    (W : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (q : PacketPolynomial s)
    (hDin : ∀ (e : Fin s), q.UsesInput e → ∀ (β : Space j.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist W → liftedDefect (E_in e β hβ) u direction z = 0) :
    ∀ (π : Space j.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β)
      (w : List (ComplexDerivativeSlot (n + k))),
      w.Sublist W →
      liftedDefect
        (polyRawScopedEval A sign j.castSucc T D_room L P E_in hL q π hπ).1
        w direction z = 0 := by
  induction q with
  | constant c =>
    intro π hπ w _
    cases direction with
    | independent m₀ =>
      change (polyRawScopedEval A sign j.castSucc T D_room L P E_in hL (.constant c) π hπ).1.jet ((m₀, true) :: w) z -
        Complex.I * (polyRawScopedEval A sign j.castSucc T D_room L P E_in hL (.constant c) π hπ).1.jet ((m₀, false) :: w) z = 0
      have h1 : (polyRawScopedEval A sign j.castSucc T D_room L P E_in hL (.constant c) π hπ).1.jet ((m₀, true) :: w) z = 0 := rfl
      have h2 : (polyRawScopedEval A sign j.castSucc T D_room L P E_in hL (.constant c) π hπ).1.jet ((m₀, false) :: w) z = 0 := rfl
      rw [h1, h2, mul_zero, sub_self]
    | path =>
      change pathDefectAt ((polyRawScopedEval A sign j.castSucc T D_room L P E_in hL (.constant c) π hπ).1.jet w) z = 0
      exact pathDefectAt_const (if w = [] then (if π = 0 then c else 0) else 0) z
  | input e =>
    intro π hπ w hsubW
    exact hDin e rfl π (hπ π (Finset.mem_singleton_self π)) w hsubW
  | add f g ihf ihg =>
    intro π hπ w hsubW
    have hf_in : ∀ e, f.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        liftedDefect (E_in e β hβ) u direction z = 0 :=
      fun e he => hDin e (Or.inl he)
    have hg_in : ∀ e, g.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        liftedDefect (E_in e β hβ) u direction z = 0 :=
      fun e he => hDin e (Or.inr he)
    let Rf := polyRawScopedEval A sign j.castSucc T D_room L P E_in hL f π
      (fun β hβ => hπ β (Finset.mem_union_left _ hβ))
    let Rg := polyRawScopedEval A sign j.castSucc T D_room L P E_in hL g π
      (fun β hβ => hπ β (Finset.mem_union_right _ hβ))
    have hdf := ihf hf_in π (fun β hβ => hπ β (Finset.mem_union_left _ hβ)) w hsubW
    have hdg := ihg hg_in π (fun β hβ => hπ β (Finset.mem_union_right _ hβ)) w hsubW
    cases direction with
    | independent m₀ =>
      change (Rf.1.jet ((m₀, true) :: w) z + Rg.1.jet ((m₀, true) :: w) z) -
        Complex.I * (Rf.1.jet ((m₀, false) :: w) z + Rg.1.jet ((m₀, false) :: w) z) = 0
      change Rf.1.jet ((m₀, true) :: w) z - Complex.I * Rf.1.jet ((m₀, false) :: w) z = 0 at hdf
      change Rg.1.jet ((m₀, true) :: w) z - Complex.I * Rg.1.jet ((m₀, false) :: w) z = 0 at hdg
      linear_combination hdf + hdg
    | path =>
      change pathDefectAt (fun z' => Rf.1.jet w z' + Rg.1.jet w z') z = 0
      change pathDefectAt (Rf.1.jet w) z = 0 at hdf
      change pathDefectAt (Rg.1.jet w) z = 0 at hdg
      have hdiff_f : DifferentiableAt ℝ (Rf.1.jet w) z :=
        liftedEvaluation_jet_differentiableAt T sign j Rf.1 hopen hroom hz w
      have hdiff_g : DifferentiableAt ℝ (Rg.1.jet w) z :=
        liftedEvaluation_jet_differentiableAt T sign j Rg.1 hopen hroom hz w
      rw [pathDefectAt_add hdiff_f hdiff_g, hdf, hdg, add_zero]
  | mul f g ihf ihg =>
    intro π hπ w hsubW
    have hf_in : ∀ e, f.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        liftedDefect (E_in e β hβ) u direction z = 0 :=
      fun e he => hDin e (Or.inl he)
    have hg_in : ∀ e, g.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        liftedDefect (E_in e β hβ) u direction z = 0 :=
      fun e he => hDin e (Or.inr he)
    let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π =>
      polyRawScopedEval A sign j.castSucc T D_room L P E_in hL f fib.val.1
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
    let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π =>
      polyRawScopedEval A sign j.castSucc T D_room L P E_in hL g fib.val.2
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
    exact rawProductEvaluation_defect_zero
      (polyRawFamily A f) (polyRawFamily A g) sign j π T hopen hroom L
      (fun fib => (left fib).1) (fun fib => (right fib).1)
      (fun fib => (left fib).2) (fun fib => (right fib).2)
      w direction z hz
      (fun fib u hu => ihf hf_in fib.val.1 _ u (hu.trans hsubW))
      (fun fib u hu => ihg hg_in fib.val.2 _ u (hu.trans hsubW))

/-- Output raw source defects of `polyOrdinaryEvaluationMap` vanish whenever all
active input raw evaluations have vanishing source defects on sublists of `word`. -/
theorem polyOutputRawDefectZeroOfInput
    (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ ((polyControlPlan A p D R).working.overlay Q_base).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (z : ℂ) (hz : z ∈ (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j))
    (hout : z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain sign ⟨j.castSucc, α⟩)
    (hIn :
      let S := (polyControlPlan A p D R).working
      let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
      let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
      ∀ (e : Fin s), p.UsesInput e →
        ∀ (β : Space j.val), (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels →
        ∀ (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
        liftedDefect ((((evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base).raw
          sign ⟨j.castSucc, β⟩)) u direction z = 0) :
    let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
    let E_poly := M.evaluateOverlay hMO E_base
    liftedDefect (E_poly.raw sign ⟨j.castSucc, α⟩) word direction z = 0 := by
  dsimp only
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := (polyControlPlan A p D R).working
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := M.evaluateOverlay hMO E_base
  let D_room := (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j) ∩ E_poly.domain sign ⟨j.castSucc, α⟩
  have hopen : IsOpen D_room :=
    (polyOperandBand_open A evalMap p S Q_base hMO E_base sign j).inter (E_poly.domain_open _ _)
  have hin : z ∈ D_room := ⟨hz, hout⟩
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (fun _ hw => polyOperandBand_subset A evalMap p S Q_base hMO E_base sign j e β hβ hw.1)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  have hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := by
    intro β hβ
    have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p S := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(sign, ⟨j.castSucc, α⟩), hmem, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    exact Finset.mem_union_right _
      (polySourceLabels_mono A p (polyTransitionClosure_refines A p S).1 hsource)
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  have hagree : ∀ (u : List (ComplexDerivativeSlot (n + k))),
      ∀ w ∈ D_room, (E_poly.raw sign ⟨j.castSucc, α⟩).jet u w = E_scoped.1.jet u w :=
    fun u w hw => liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
      hElift rfl w hw.2 hw u
  rw [liftedDefect_congr_on_open (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
    hopen hin hagree word direction]
  exact polyRawScopedEval_defect_zero A sign j T_base hopen (fun _ hw => hw.1.1) L P E_in hL z hin word direction p
    (fun e he β hβ u hsub => hIn e he β hβ u hsub) α hα word (List.Sublist.refl word)

private theorem expJetSplit_ne_nil {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d)))
    {vs : List (List (ComplexDerivativeSlot d))}
    (hvs : vs ∈ expJetSplit s₀ us) :
    vs ≠ [] := by
  cases us with
  | nil => cases hvs
  | cons u us =>
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    rcases hvs with rfl | ⟨rest, _, rfl⟩ <;> simp

private theorem expJetForm_cons_ne_nil {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (ss : List (ComplexDerivativeSlot d))
    {p : ℂ × List (List (ComplexDerivativeSlot d))}
    (hp : p ∈ expJetForm (s₀ :: ss)) :
    p.2 ≠ [] := by
  simp only [expJetForm, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_singleton] at hp
  obtain ⟨⟨c, us⟩, _, hp⟩ := hp
  rcases hp with ⟨vs, hvs, rfl⟩ | rfl
  · exact expJetSplit_ne_nil s₀ us hvs
  · simp

/-- At child exponent `0`, `transitionWeightJet` is `1` at the empty word and `0`
at every non-empty word. -/
theorem transitionWeightJet_zero {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionWeightJet E sign j 0 q₁ z = if q₁ = [] then 1 else 0 := by
  cases q₁ with
  | nil =>
    simp [transitionWeightJet, expJetForm]
  | cons s₀ ss =>
    simp only [reduceCtorEq, ite_false]
    unfold transitionWeightJet
    have hsum : ((expJetForm (s₀ :: ss)).map fun p =>
        p.1 * ((p.2.map fun u => -((0 : ℝ) : ℂ) * expScaleJet E sign j u z).prod)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hne := expJetForm_cons_ne_nil s₀ ss hp
      cases hp2 : p.2 with
      | nil => exact (hne hp2).elim
      | cons u₀ us =>
        simp
    rw [hsum, zero_mul]

/-- Leibniz convolution with `if qp.1 = [] then 1 else 0` reproduces `f w`. -/
theorem wordSplits_sum_ite_fst_nil {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f : List (ComplexDerivativeSlot d) → ℂ) :
    ((wordSplits w).map fun qp => (if qp.1 = [] then (1 : ℂ) else 0) * f qp.2).sum = f w := by
  induction w generalizing f with
  | nil =>
    simp [wordSplits]
  | cons slot rest ih =>
    simp only [wordSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have hleft : ((wordSplits rest).map fun x : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
        (if (slot :: x.1) = [] then (1 : ℂ) else 0) * f x.2).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      simp
    rw [hleft, zero_add]
    exact ih (fun u => f (slot :: u))

/-- Leibniz convolution with `transitionWeightJet E sign j 0` reproduces `f w`. -/
theorem wordSplits_transitionWeightJet_zero {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (f : List (ComplexDerivativeSlot (n + k)) → ℂ) :
    ((wordSplits w).map fun qp =>
      transitionWeightJet E sign j 0 qp.1 z * f qp.2).sum = f w := by
  have hcongr : ((wordSplits w).map fun qp =>
      transitionWeightJet E sign j 0 qp.1 z * f qp.2) =
      ((wordSplits w).map fun qp => (if qp.1 = [] then (1 : ℂ) else 0) * f qp.2) := by
    apply List.map_congr_left
    intro qp _
    rw [transitionWeightJet_zero]
  rw [hcongr, wordSplits_sum_ite_fst_nil]

theorem polyTerminalCoefficient_constant_value (A : PacketTuple C s) (c : ℂ)
    (sign : Bool) (ν : Space m) (x : ComplexSpace n) :
    (polyTerminalCoefficient A (.constant c) sign ν).value x =
      if ν = 0 then c else 0 := rfl

theorem castLeaf_eq_zero_iff (α : PacketLabel m) (h : α.1.val = m) :
    castLeaf α h = 0 ↔ α.2 = 0 := by
  constructor
  · intro h0
    funext i
    have hi := congrFun h0 (Fin.cast h i)
    simpa [castLeaf] using hi
  · intro h0
    funext i
    have hi := congrFun h0 (Fin.cast h.symm i)
    simpa [castLeaf] using hi

theorem polyOrdinaryTerminalRaw_constant_value (A : PacketTuple C s) (c : ℂ)
    (sign : Bool) (α : PacketLabel m)
    (r : ((polyOrdinaryTerminalCore A (.constant c)).raw sign α).Representative)
    (y : ComplexSpace (n + k)) :
    ((polyOrdinaryTerminalCore A (.constant c)).raw sign α).value r y =
      if α.2 = 0 then c else 0 := by
  by_cases h : α.1.val = m
  · have hraw : (polyOrdinaryTerminalCore A (.constant c)).raw sign α =
        ordinaryLifted Tag k
          (polyTerminalCoefficient A (.constant c) sign (castLeaf α h)) :=
      dite_eq_left h
    rw [raw_value_of_eq hraw r y]
    change (polyTerminalCoefficient A (.constant c) sign (castLeaf α h)).value
      (ordinaryProjection y) = _
    rw [polyTerminalCoefficient_constant_value]
    simp only [castLeaf_eq_zero_iff]
  · have hraw : (polyOrdinaryTerminalCore A (.constant c)).raw sign α =
        (polyPacketCore A (.constant c)).raw sign α :=
      dite_eq_right h
    rw [raw_value_of_eq hraw r y]
    rfl

theorem polyConstant_raw_jet_eq (A : PacketTuple C s) (c : ℂ)
    (sign : Bool) (α : PacketLabel m)
    {D_set : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation ((polyOrdinaryTerminalCore A (.constant c)).raw sign α) D_set input)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ D_set) :
    V.jet word z = complexIndependentJet word (fun _ => if α.2 = 0 then c else 0) (input z) := by
  obtain ⟨r⟩ := V.sample_representative hz
  rw [evaluation_jet_at_representative V hz r word]
  have hfun : ((polyOrdinaryTerminalCore A (.constant c)).raw sign α).value r.representative =
      fun _ => if α.2 = 0 then c else 0 :=
    funext (polyOrdinaryTerminalRaw_constant_value A c sign α r.representative)
  rw [hfun]

theorem polyControlPlan_constant_truncation_terms (A : PacketTuple C s) (c : ℂ)
    (D : PacketData C) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.constant c) D R).working.transitions) :
    ((polyControlPlan A (.constant c) D R).truncation t ht).terms = {0} := by
  ext a
  rw [((polyControlPlan A (.constant c) D R).truncation t ht).exact_terms]
  have hcut : 0 < ((polyControlPlan A (.constant c) D R).truncation t ht).cutoff :=
    sourcePrefixTruncation_positive _ _ _ _ _
  have hchild : a ∈ (polyOrdinaryTerminalCore A (.constant c)).tree.children t.sign t.band t.prefixValues ↔
      a = 0 := Iff.rfl
  rw [hchild, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hcut⟩⟩

/-- For `p = .constant c`, every transition remainder jet of `polyOrdinaryTerminalCore A (.constant c)`
vanishes identically (both non-terminal and terminal transitions). -/
theorem polyConstant_transitionRemainderJet_eq_zero (A : PacketTuple C s) (c : ℂ)
    (D : PacketData C) (R : PacketRequest m n k b)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A (.constant c)) T)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.constant c) D R).working.transitions)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hparentD : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchildD : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    transitionRemainderJet E t
      ((polyControlPlan A (.constant c) D R).truncation t ht).terms word z = 0 := by
  unfold transitionRemainderJet
  rw [polyControlPlan_constant_truncation_terms A c D R t ht, Finset.sum_singleton,
    wordSplits_transitionWeightJet_zero E t.sign t.band word z
      (fun u => (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).jet u z),
    polyConstant_raw_jet_eq A c t.sign ⟨t.band.castSucc, t.prefixValues⟩ _ word hparentD,
    polyConstant_raw_jet_eq A c t.sign (PacketLabel.child t.band t.prefixValues 0) _ word hchildD]
  have hsnoc : (PacketLabel.child t.band t.prefixValues 0).2 = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h
      funext i
      have hi : (PacketLabel.child t.band t.prefixValues 0).2 i.castSucc = (0 : ℝ) :=
        congrFun h i.castSucc
      simpa [PacketLabel.child] using hi
    · intro h
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change (PacketLabel.child t.band t.prefixValues 0).2 (Fin.last _) = (0 : ℝ)
        simp [PacketLabel.child]
      · intro j
        change (PacketLabel.child t.band t.prefixValues 0).2 j.castSucc = (0 : ℝ)
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h j
        simpa [PacketLabel.child] using hj
  have hcond : (if (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).2 = 0 then c else 0) =
      (if (PacketLabel.child t.band t.prefixValues 0).2 = 0 then c else 0) := by
    change (if t.prefixValues = 0 then c else 0) = _
    simp only [hsnoc]
  rw [hcond, sub_self]

/-- Any two `polyRawScopedEval` evaluations of `(polyRawFamily A q).raw sign ⟨d, π⟩`
with the same lift `L` and input `T.input` have identical jets on `D_room`. -/
theorem polyRawScopedEval_jet_congr (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1))
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    (D_room : Set ℂ) (L : Tag)
    (P₁ P₂ : Space d.val → Prop)
    (E_in₁ : ∀ (e : Fin s) (β : Space d.val), P₁ β →
      LiftedEvaluation ((A.core e).raw sign ⟨d, β⟩) D_room T.input)
    (E_in₂ : ∀ (e : Fin s) (β : Space d.val), P₂ β →
      LiftedEvaluation ((A.core e).raw sign ⟨d, β⟩) D_room T.input)
    (hL₁ : ∀ (e : Fin s) (β : Space d.val) (hβ : P₁ β), (E_in₁ e β hβ).lift = L)
    (hL₂ : ∀ (e : Fin s) (β : Space d.val) (hβ : P₂ β), (E_in₂ e β hβ).lift = L)
    (q : PacketPolynomial s) (π : Space d.val)
    (hπ₁ : ∀ β ∈ polyRawSourcePrefixes A sign q d π, P₁ β)
    (hπ₂ : ∀ β ∈ polyRawSourcePrefixes A sign q d π, P₂ β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ D_room) :
    ((polyRawScopedEval A sign d T D_room L P₁ E_in₁ hL₁ q π hπ₁).1).jet word z =
      ((polyRawScopedEval A sign d T D_room L P₂ E_in₂ hL₂ q π hπ₂).1).jet word z := by
  let R₁ := polyRawScopedEval A sign d T D_room L P₁ E_in₁ hL₁ q π hπ₁
  let R₂ := polyRawScopedEval A sign d T D_room L P₂ E_in₂ hL₂ q π hπ₂
  exact liftedEvaluation_jet_agree R₁.1 R₂.1 (R₁.2.trans R₂.2.symm) rfl z hz hz word

/-- Scoped evaluation of `(polyRawFamily A q).raw sign ⟨j.castSucc, α⟩` on
the common operand domain for any sub-polynomial `q : PacketPolynomial s`
whose source prefixes lie in `(polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels`. -/
def polySubBandScopedEval (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m)
    (q : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels) :
    LiftedEvaluation ((polyRawFamily A q).raw sign ⟨j.castSucc, α⟩)
      (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j) T_base.input :=
  let S := (polyControlPlan A p D R).working
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let D_room := (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (fun _ hz => polyOperandBand_subset A evalMap p S Q_base hMO E_base sign j e β (by simpa only [P, PacketRequest.overlay] using hβ) hz)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  (polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL q α hα).1

theorem polyBandScopedEval_source_prefixes (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ (polyControlPlan A p D R).working.labels) :
    ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels := by
  intro β hβ
  have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈
      polySourceLabels A p (polyControlPlan A p D R).working := by
    apply Finset.mem_biUnion.mpr
    exact ⟨(sign, ⟨j.castSucc, α⟩), hmem, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
  exact Finset.mem_union_right _
    (polySourceLabels_mono A p (polyTransitionClosure_refines A p _).1 hsource)

/-- Scoped evaluation of `(polyRawFamily A p).raw sign ⟨j.castSucc, α⟩` on
the common operand domain constructed directly from the prepared
input evaluations `(evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base`. -/
def polyBandScopedEval (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ (polyControlPlan A p D R).working.labels) :
    LiftedEvaluation ((polyRawFamily A p).raw sign ⟨j.castSucc, α⟩)
      (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j) T_base.input :=
  polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j p α
    (polyBandScopedEval_source_prefixes A p D R sign j α hmem)

/-- On the common input and output domains, every requested band raw jet of
`M.evaluateOverlay hMO E_base` equals the jet of `polyBandScopedEval`. -/
theorem polyOrdinaryEvaluation_raw_jet_eq_bandScopedEval (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ (polyControlPlan A p D R).working.labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j))
    (hout : z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain sign ⟨j.castSucc, α⟩) :
    (((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
      hMO E_base).raw sign ⟨j.castSucc, α⟩).jet word z =
      (polyBandScopedEval A evalMap p D R Q_base hMO E_base sign j α hmem).jet word z := by
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := (polyControlPlan A p D R).working
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := M.evaluateOverlay hMO E_base
  let D_room := (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (fun _ hz => polyOperandBand_subset A evalMap p S Q_base hMO E_base sign j e β hβ hz)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  have hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := by
    intro β hβ
    have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p S := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(sign, ⟨j.castSucc, α⟩), hmem, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    exact Finset.mem_union_right _
      (polySourceLabels_mono A p (polyTransitionClosure_refines A p S).1 hsource)
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  have hz_poly : z ∈ E_poly.domain sign ⟨j.castSucc, α⟩ :=
    hout
  exact liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
    hElift rfl z hz_poly hz word

/-- On `E.domain sign α`, every terminal leaf raw jet (`h : α.1.val = m`) of
`polyOrdinaryTerminalCore A p` equals the independent jet of `polyTerminalCoefficient A p`. -/
theorem polyOrdinaryTerminal_leaf_jet_eq (A : PacketTuple C s) (p : PacketPolynomial s)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ E.domain sign α) :
    (E.raw sign α).jet word z =
      complexIndependentJet word
        (fun y => (polyTerminalCoefficient A p sign (castLeaf α h)).value (ordinaryProjection y))
        (T.input z) := by
  obtain ⟨r⟩ := (E.raw sign α).sample_representative hz
  rw [evaluation_jet_at_representative (E.raw sign α) hz r word]
  have hraw : (polyOrdinaryTerminalCore A p).raw sign α =
      ordinaryLifted Tag k (polyTerminalCoefficient A p sign (castLeaf α h)) :=
    dite_eq_left h
  have hval : ((polyOrdinaryTerminalCore A p).raw sign α).value r.representative =
      fun y => (polyTerminalCoefficient A p sign (castLeaf α h)).value (ordinaryProjection y) := by
    funext y
    exact raw_value_of_eq hraw r.representative y
  rw [hval]

/-- The polynomial plan keeps its actual child labels when it adds the
transition parents. Source: 03-separation.tex:132–147 and 04-calculus.tex:291–306. -/
theorem polyControlPlan_child_label (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (polyControlPlan A p D R).working.transitions) (a : ℝ)
    (ha : a ∈ ((polyControlPlan A p D R).truncation t ht).terms) :
    (t.sign, PacketLabel.child t.band t.prefixValues a) ∈ (polyControlPlan A p D R).working.labels :=
  Finset.mem_union_left _ (polyPlan_child_label A p D (withZeros C R) t ht a ha)

/-- Base-evaluation formula for a non-terminal polynomial transition remainder jet
(`h : t.band.val + 1 < m`), expressed purely in terms of `polyBandScopedEval`
(on the prepared input evaluations `(evalMap e).evaluateOverlay ... E_base`) and
`transitionWeightJet E_base`. -/
def polyBaseNonterminalTransitionRemainderJet (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (polyBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band t.prefixValues
    (polyControlPlan_parent_requested A p D R t ht)).jet word z -
    ∑ c ∈ ((polyControlPlan A p D R).truncation t ht).terms.attach,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
          (polyBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
            (Fin.snoc t.prefixValues c.1)
            (polyControlPlan_child_label A p D R t ht c.1 c.2)).jet qp.2 z).sum

theorem polyNonterminalTransitionRemainderJet_eq_base (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base z)
    (hparentD : z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchildD : ∀ c ∈ ((polyControlPlan A p D R).truncation t ht).terms,
      z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c)) :
    transitionRemainderJet
      ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay hMO E_base)
      t ((polyControlPlan A p D R).truncation t ht).terms word z =
      polyBaseNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t ht h word z := by
  unfold transitionRemainderJet polyBaseNonterminalTransitionRemainderJet
  have hzj := polyOperandBand_mem A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base
    t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) reads
  have hzj' := polyOperandBand_next A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base t h hz reads
  rw [polyOrdinaryEvaluation_raw_jet_eq_bandScopedEval A evalMap p D R Q_base hMO E_base
    t.sign t.band t.prefixValues (polyControlPlan_parent_requested A p D R t ht) word hzj hparentD]
  rw [← Finset.sum_attach ((polyControlPlan A p D R).truncation t ht).terms]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [show PacketLabel.child t.band t.prefixValues c.1 =
      ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, Fin.snoc t.prefixValues c.1⟩ from rfl]
  rw [polyOrdinaryEvaluation_raw_jet_eq_bandScopedEval A evalMap p D R Q_base hMO E_base
    t.sign ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c.1)
    (polyControlPlan_child_label A p D R t ht c.1 c.2) qp.2 hzj' (hchildD c.1 c.2)]
  rfl

/-- Base-evaluation formula for a terminal polynomial transition remainder jet
(`hlast : t.band.val + 1 = m`), expressed purely in terms of `polyBandScopedEval`
at `t.band`, `polyTerminalCoefficient A p` at the leaf children, and
`transitionWeightJet E_base`. -/
def polyBaseTerminalTransitionRemainderJet (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (polyBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band t.prefixValues
    (polyControlPlan_parent_requested A p D R t ht)).jet word z -
    ∑ c ∈ ((polyControlPlan A p D R).truncation t ht).terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          complexIndependentJet qp.2
            (fun y => (polyTerminalCoefficient A p t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
              (ordinaryProjection y))
            (T_base.input z)).sum

theorem polyTerminalTransitionRemainderJet_eq_base (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base z)
    (hparentD : z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchildD : ∀ c ∈ ((polyControlPlan A p D R).truncation t ht).terms,
      z ∈ ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
        hMO E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c)) :
    transitionRemainderJet
      ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay hMO E_base)
      t ((polyControlPlan A p D R).truncation t ht).terms word z =
      polyBaseTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t ht hlast word z := by
  unfold transitionRemainderJet polyBaseTerminalTransitionRemainderJet
  rw [polyOrdinaryEvaluation_raw_jet_eq_bandScopedEval A evalMap p D R Q_base hMO E_base
    t.sign t.band t.prefixValues (polyControlPlan_parent_requested A p D R t ht) word
      (polyOperandBand_mem A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base
        t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) reads) hparentD]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  rw [polyOrdinaryTerminal_leaf_jet_eq A p
    ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay hMO E_base)
    t.sign (PacketLabel.child t.band t.prefixValues c) hlast qp.2 (hchildD c hc)]
  rfl

/-- `expScaleJet` depends only on the current-band logarithm jets `(E.logarithm sign j j).jet`. -/
theorem expScaleJet_congr_logarithm {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {C₁ C₂ : PacketCore Tag F n b}
    (E₁ : PacketEvaluation C₁ T₁) (E₂ : PacketEvaluation C₂ T₂)
    (sign : Bool) (j : Fin m) (z : ℂ)
    (hlog : ∀ u, (E₁.logarithm sign j j).jet u z = (E₂.logarithm sign j j).jet u z)
    (u : List (ComplexDerivativeSlot (n + k))) :
    expScaleJet E₁ sign j u z = expScaleJet E₂ sign j u z := by
  unfold expScaleJet
  rw [hlog []]
  congr 1
  apply list_sum_congr
  intro p _
  congr 1
  congr 1
  apply List.map_congr_left
  intro u' _
  exact hlog u'

/-- `transitionWeightJet` depends only on the current-band logarithm jets
`(E.logarithm sign j j).jet`. -/
theorem transitionWeightJet_congr_logarithm {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {C₁ C₂ : PacketCore Tag F n b}
    (E₁ : PacketEvaluation C₁ T₁) (E₂ : PacketEvaluation C₂ T₂)
    (sign : Bool) (j : Fin m) (c : ℝ) (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hlog : ∀ u, (E₁.logarithm sign j j).jet u z = (E₂.logarithm sign j j).jet u z) :
    transitionWeightJet E₁ sign j c q₁ z = transitionWeightJet E₂ sign j c q₁ z := by
  unfold transitionWeightJet
  rw [hlog []]
  congr 1
  apply list_sum_congr
  intro p _
  congr 1
  congr 1
  apply List.map_congr_left
  intro u _
  rw [expScaleJet_congr_logarithm E₁ E₂ sign j z hlog u]

/-- Any `PreparedPacketEvaluationMap` preserving `logarithm` preserves all
logarithm jets on `(T_base.geometry.room sign j).domain`. -/
theorem evaluateWeaken_logarithm_jet_eq {D_core : PacketCore Tag F n b}
    (M : LooseEvaluationMap C D_core) (hlog : D_core.logarithm = C.logarithm)
    {S_in Q_base : PacketRequest m n k b}
    (h_in : (M.prepare S_in).Refines Q_base)
    {T_base : PacketTest F n b Q_base} (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j l : Fin m) (u : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room sign j).domain) :
    ((M.evaluateOverlay h_in E_base).logarithm sign j l).jet u z =
      (E_base.logarithm sign j l).jet u z := by
  let E_in := M.evaluateOverlay h_in E_base
  have hfun : D_core.logarithm sign j l = C.logarithm sign j l :=
    congrFun (congrFun (congrFun hlog sign) j) l
  have hlift : (E_in.logarithm sign j l).lift = (E_base.logarithm sign j l).lift := by
    rw [E_in.logarithm_lift, E_base.logarithm_lift]
    exact congrFun (congrFun (M.evaluateOverlay_lift h_in E_base) sign) j
  exact liftedEvaluation_jet_agree_fun hfun (E_in.logarithm sign j l) (E_base.logarithm sign j l)
    hlift rfl z (T_base.mem_weaken_domain_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines S_in).trans h_in)) rfl hz) hz u

/-- Any `PreparedPacketEvaluationMap` preserving `logarithm` preserves
`transitionWeightJet` on `(T_base.geometry.room sign j).domain`. -/
theorem transitionWeightJet_evaluateWeaken_eq {D_core : PacketCore Tag F n b}
    (M : LooseEvaluationMap C D_core) (hlog : D_core.logarithm = C.logarithm)
    {S_in Q_base : PacketRequest m n k b}
    (h_in : (M.prepare S_in).Refines Q_base)
    {T_base : PacketTest F n b Q_base} (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (c : ℝ) (q₁ : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room sign j).domain) :
    transitionWeightJet (M.evaluateOverlay h_in E_base) sign j c q₁ z =
      transitionWeightJet E_base sign j c q₁ z :=
  transitionWeightJet_congr_logarithm (M.evaluateOverlay h_in E_base) E_base sign j c q₁ z
    (fun u => evaluateWeaken_logarithm_jet_eq M hlog h_in E_base sign j j u hz)

/-- At `p = .input e`, `polyBandScopedEval` evaluates definitionally to the
prepared input evaluation `(evalMap e).evaluateOverlay ... E_base`. -/
theorem polyBandScopedEval_input_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (e : Fin s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.input e)).prepare
      (polyControlPlan A (.input e) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ (polyControlPlan A (.input e) D R).working.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polyBandScopedEval A evalMap (.input e) D R Q_base hMO E_base sign j α hmem).jet word z =
      (((evalMap e).evaluateOverlay
        (((commonSourcePreparation { A with evaluationMap := evalMap }
          (polyOrdinarySourceRequest A (.input e) (polyTransitionClosure A (.input e) (polyControlPlan A (.input e) D R).working))).source e).trans hMO)
        E_base).raw sign ⟨j.castSucc, α⟩).jet word z := rfl

/-- At `p = .input e`, `polyBaseNonterminalTransitionRemainderJet` reduces to
`transitionRemainderJet` of the prepared input evaluation `(evalMap e).evaluateOverlay ... E_base`. -/
theorem polyBaseNonterminalTransitionRemainderJet_input_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (e : Fin s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.input e)).prepare
      (polyControlPlan A (.input e) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.input e) D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    polyBaseNonterminalTransitionRemainderJet A evalMap (.input e) D R Q_base hMO E_base t ht h word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A (.input e) (polyTransitionClosure A (.input e) (polyControlPlan A (.input e) D R).working))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms word z := by
  unfold polyBaseNonterminalTransitionRemainderJet transitionRemainderJet
  rw [polyBandScopedEval_input_jet_eq A evalMap e D R Q_base hMO E_base
    t.sign t.band t.prefixValues (polyControlPlan_parent_requested A (.input e) D R t ht) word z]
  change _ - ∑ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms.attach, _ = _
  rw [← Finset.sum_attach (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [polyBandScopedEval_input_jet_eq A evalMap e D R Q_base hMO E_base
    t.sign ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c.1)
    (polyControlPlan_child_label A (.input e) D R t ht c.1 c.2) qp.2 z]
  rw [← transitionWeightJet_evaluateWeaken_eq (evalMap e) (A.logarithm e)
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A (.input e) (polyTransitionClosure A (.input e) (polyControlPlan A (.input e) D R).working))).source e).trans hMO)
    E_base t.sign t.band c.1 qp.1 hz]
  rfl

/-- At `q = .constant c`, `polySubBandScopedEval` evaluates definitionally to
`if word = [] then (if α = 0 then c else 0) else 0`. -/
theorem polySubBandScopedEval_constant_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (c : ℂ) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.constant c) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j (.constant c) α hα).jet word z =
      (if word = [] then (if α = 0 then c else 0) else 0) := rfl

/-- At `q = .input e`, `polySubBandScopedEval` evaluates definitionally to the
prepared input evaluation `(evalMap e).evaluateOverlay ... E_base`. -/
theorem polySubBandScopedEval_input_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (e : Fin s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.input e) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j (.input e) α hα).jet word z =
      (((evalMap e).evaluateOverlay
        (((commonSourcePreparation { A with evaluationMap := evalMap }
          (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
        E_base).raw sign ⟨j.castSucc, α⟩).jet word z := rfl

/-- At `q = .add f g`, `polySubBandScopedEval` evaluates definitionally to the
sum of the `polySubBandScopedEval` jets of `f` and `g`. -/
theorem polySubBandScopedEval_add_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (f g : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.add f g) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j (.add f g) α hα).jet word z =
      (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j f α
        (fun β hβ => hα β (Finset.mem_union_left _ hβ))).jet word z +
      (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j g α
        (fun β hβ => hα β (Finset.mem_union_right _ hβ))).jet word z := rfl

/-- At `q = .mul f g`, `polySubBandScopedEval` expands on `(T_base.geometry.room sign j).domain`
into the finite convolution sum over `RawProductIndex` and `wordSplits`. -/
theorem polySubBandScopedEval_mul_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (f g : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.mul f g) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j)) :
    (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j (.mul f g) α hα).jet word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j f fib.val.1
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base sign j g fib.val.2
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum := by
  let S := (polyControlPlan A p D R).working
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let D_room := (polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (fun _ hz => polyOperandBand_subset A evalMap p S Q_base hMO E_base sign j e β hβ hz)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α =>
    polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL f fib.val.1
      (fun β hβ => hα β (Finset.mem_biUnion.mpr
        ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
  let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α =>
    polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL g fib.val.2
      (fun β hβ => hα β (Finset.mem_biUnion.mpr
        ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
  exact rawProductEvaluation_jet_eq sign j.castSucc α D_room T_base.input L
    (fun fib => (left fib).1) (fun fib => (right fib).1)
    (fun fib => (left fib).2) (fun fib => (right fib).2) word z hz

/-- Any `LiftedEvaluation` of `(polyRawFamily A q).raw sign (PacketLabel.child j α a)`
at an absent child `a ∉ (polyRawFamily A q).tree.children sign j α` has vanishing
jets on `D_room`. -/
theorem liftedEvaluation_jet_zero_of_absent_raw (A : PacketTuple C s)
    (q : PacketPolynomial s) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (habsent : a ∉ (polyRawFamily A q).tree.children sign j α)
    {D_room : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E_child : LiftedEvaluation ((polyRawFamily A q).raw sign (PacketLabel.child j α a)) D_room input)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ D_room) :
    E_child.jet word z = 0 := by
  obtain ⟨r⟩ := E_child.sample_representative hz
  rw [evaluation_jet_at_representative E_child hz r word]
  have hopen : IsOpen (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative) :=
    ((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain_open r.representative
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).value r.representative)
      (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative) :=
    ((polyRawFamily A q).raw sign (PacketLabel.child j α a)).smooth r.representative
  have hdiff : ∀ u y, y ∈ ((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative →
      DifferentiableAt ℝ (complexIndependentJet u
        (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).value r.representative)) y :=
    smooth_jets_differentiable _ _ hopen hsmooth
  rw [complexIndependentJet_eventuallyEq word
    (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).value r.representative)
    (fun _ => 0)
    (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative)
    hopen hdiff
    (fun y hy => polyRawFamily_absent A q sign j α a habsent r.representative y hy)
    (input z) r.contains]
  exact congrFun (complexIndependentJet_zero word) (input z)

/-- At the last band `hlast : j.val + 1 = m`, any absent child
`a ∉ (polyRawFamily A q).tree.children sign j α` has identically vanishing
`polyTerminalCoefficient`. -/
theorem polyTerminalCoefficient_zero_of_absent_child (A : PacketTuple C s)
    (q : PacketPolynomial s) (sign : Bool) (j : Fin m) (hlast : j.val + 1 = m)
    (α : Space j.val) (a : ℝ)
    (habsent : a ∉ (polyRawFamily A q).tree.children sign j α) :
    (polyTerminalCoefficient A q sign (castLeaf (PacketLabel.child j α a) hlast)).value =
      fun _ => 0 := by
  funext y
  apply polyTerminalCoefficient_zero_of_absent_leaf A q sign
    (castLeaf (PacketLabel.child j α a) hlast) j hlast
  rw [castLeaf_child j α a hlast, castLeaf_child_prefix j α a hlast]
  exact habsent

private theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Sub-polynomial non-terminal transition remainder jet for any sub-polynomial `q`
and any child term finset `terms`, fixing the ambient polynomial `p` and
refinement `hMO`. -/
def polySubNonterminalTransitionRemainderJet (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (q : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band q t.prefixValues
    hparent).jet word z -
    ∑ c ∈ terms.attach,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
            (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum

/-- At `q = p` and `terms = ((polyControlPlan A p D R).truncation t ht).terms`,
`polySubNonterminalTransitionRemainderJet` is definitionally equal to
`polyBaseNonterminalTransitionRemainderJet`. -/
theorem polySubNonterminalTransitionRemainderJet_eq_base (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polyBaseNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t ht h word z =
      polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h p
        ((polyControlPlan A p D R).truncation t ht).terms
        (polyBandScopedEval_source_prefixes A p D R t.sign t.band t.prefixValues
          (polyControlPlan_parent_requested A p D R t ht))
        (fun c hc => polyBandScopedEval_source_prefixes A p D R t.sign ⟨t.band.val + 1, h⟩
          (Fin.snoc t.prefixValues c) (polyControlPlan_child_label A p D R t ht c hc))
        word z := rfl

/-- At `q = .add f g`, `polySubNonterminalTransitionRemainderJet` over any child
finset `terms` splits into the sum of the `f` and `g` remainders over `terms`. -/
theorem polySubNonterminalTransitionRemainderJet_add_same_terms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      (.add f g) terms hparent hchild word z =
      polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
        f terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => hchild c hc β (Finset.mem_union_left _ hβ))
        word z +
      polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
        g terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => hchild c hc β (Finset.mem_union_right _ hβ))
        word z := by
  unfold polySubNonterminalTransitionRemainderJet
  rw [polySubBandScopedEval_add_jet_eq]
  have hsum :
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
              (.add f g) (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum =
      (∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
              f (Fin.snoc t.prefixValues c.1)
              (fun β hβ => hchild c.1 c.2 β (Finset.mem_union_left _ hβ))).jet qp.2 z).sum) +
      (∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
              g (Fin.snoc t.prefixValues c.1)
              (fun β hβ => hchild c.1 c.2 β (Finset.mem_union_right _ hβ))).jet qp.2 z).sum) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← list_map_add_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    rw [polySubBandScopedEval_add_jet_eq, mul_add]
  rw [hsum]
  ring

theorem sourcePrefixTruncation_terms_subset
    {T₁ T₂ : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (hsub : T₁.children sign j α ⊆ T₂.children sign j α) :
    (sourcePrefixTruncation T₁ sign j α M).terms ⊆
      (sourcePrefixTruncation T₂ sign j α M).terms := by
  intro c hc
  rw [(sourcePrefixTruncation T₁ sign j α M).exact_terms] at hc
  rw [(sourcePrefixTruncation T₂ sign j α M).exact_terms]
  exact ⟨hsub hc.1, hc.2⟩

theorem not_mem_children_of_not_mem_sourcePrefixTruncation
    {T₁ T₂ : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation T₂ sign j α M).terms)
    (hnot : c ∉ (sourcePrefixTruncation T₁ sign j α M).terms) :
    c ∉ T₁.children sign j α := by
  intro hmem
  apply hnot
  rw [(sourcePrefixTruncation T₂ sign j α M).exact_terms] at hc
  rw [(sourcePrefixTruncation T₁ sign j α M).exact_terms]
  exact ⟨hmem, hc.2⟩

private theorem list_map_zero_sum {α : Type*} (l : List α) :
    (l.map fun _ : α => (0 : ℂ)).sum = 0 := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih, zero_add]

/-- Restricting the child finset `terms` in `polySubNonterminalTransitionRemainderJet`
to a subset `terms_sub ⊆ terms` does not change the remainder jet on
`(T_base.geometry.room t.sign ⟨t.band.val + 1, h⟩).domain` whenever every
`c ∈ terms \ terms_sub` is absent from `(polyRawFamily A q).tree.children t.sign t.band t.prefixValues`. -/
theorem polySubNonterminalTransitionRemainderJet_subset_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (q : PacketPolynomial s) (terms terms_sub : Finset ℝ)
    (hsub : terms_sub ⊆ terms)
    (habsent : ∀ c ∈ terms, c ∉ terms_sub →
      c ∉ (polyRawFamily A q).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz' : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base
      t.sign ⟨t.band.val + 1, h⟩) :
    polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      q terms hparent hchild word z =
      polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
        q terms_sub hparent (fun c hc => hchild c (hsub hc)) word z := by
  classical
  unfold polySubNonterminalTransitionRemainderJet
  congr 1
  let F_term : ℝ → ℂ := fun c =>
    if hc : c ∈ terms then
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
            (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z).sum
    else 0
  have h1 :
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
              (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum =
      ∑ c ∈ terms, F_term c := by
    rw [← Finset.sum_attach terms F_term]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F_term]
    rw [dite_eq_left c.2]
  have h2 :
      ∑ c ∈ terms_sub.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
              (Fin.snoc t.prefixValues c.1) (hchild c.1 (hsub c.2))).jet qp.2 z).sum =
      ∑ c ∈ terms_sub, F_term c := by
    rw [← Finset.sum_attach terms_sub F_term]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F_term]
    rw [dite_eq_left (hsub c.2)]
  rw [h1, h2]
  symm
  apply Finset.sum_subset hsub
  intro c hc hnot
  dsimp only [F_term]
  rw [dite_eq_left hc]
  have hzero :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
            (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z) =
      (wordSplits word).map (fun _ => (0 : ℂ)) := by
    apply List.map_congr_left
    intro qp _
    have hj0 : (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
        (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z = 0 :=
      liftedEvaluation_jet_zero_of_absent_raw A q t.sign t.band t.prefixValues c
        (habsent c hc hnot)
        (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩ q
          (Fin.snoc t.prefixValues c) (hchild c hc))
        qp.2 hz'
    rw [hj0, mul_zero]
  rw [hzero, list_map_zero_sum]

/-- At `q = .add f g` and `terms = (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree ...).terms`,
`polySubNonterminalTransitionRemainderJet` decomposes into the sum of the `f` and `g`
remainders over their respective `sourcePrefixTruncation` finsets. -/
theorem polySubNonterminalTransitionRemainderJet_add_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz' : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base
      t.sign ⟨t.band.val + 1, h⟩) :
    polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      (.add f g)
      (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z =
      polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => hchild c
          (sourcePrefixTruncation_terms_subset (Set.subset_union_left) hc)
          β (Finset.mem_union_left _ hβ))
        word z +
      polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => hchild c
          (sourcePrefixTruncation_terms_subset (Set.subset_union_right) hc)
          β (Finset.mem_union_right _ hβ))
        word z := by
  rw [polySubNonterminalTransitionRemainderJet_add_same_terms]
  congr 1
  · exact polySubNonterminalTransitionRemainderJet_subset_eq A evalMap p D R Q_base hMO E_base t h f
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_left)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ _ word hz'
  · exact polySubNonterminalTransitionRemainderJet_subset_eq A evalMap p D R Q_base hMO E_base t h g
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_right)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ _ word hz'

/-- At `q = .input e`, `polySubNonterminalTransitionRemainderJet` for any ambient
polynomial `p` reduces to `transitionRemainderJet` of the prepared input evaluation
`(evalMap e).evaluateOverlay ... E_base`. -/
theorem polySubNonterminalTransitionRemainderJet_input_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (e : Fin s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.input e)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      (.input e)
      (sourcePrefixTruncation (polyRawFamily A (.input e)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms word z := by
  unfold polySubNonterminalTransitionRemainderJet transitionRemainderJet
  rw [polySubBandScopedEval_input_jet_eq A evalMap p D R Q_base hMO E_base
    t.sign t.band e t.prefixValues hparent word z]
  change _ - ∑ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms.attach, _ = _
  rw [← Finset.sum_attach (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [polySubBandScopedEval_input_jet_eq A evalMap p D R Q_base hMO E_base
    t.sign ⟨t.band.val + 1, h⟩ e (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2) qp.2 z]
  rw [← transitionWeightJet_evaluateWeaken_eq (evalMap e) (A.logarithm e)
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
    E_base t.sign t.band c.1 qp.1 hz]
  rfl

/-- At `q = .constant c`, `polySubNonterminalTransitionRemainderJet` for any ambient
polynomial `p` vanishes identically. -/
theorem polySubNonterminalTransitionRemainderJet_constant_eq_zero (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (c : ℂ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues a),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z = 0 := by
  have hterms : (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms = {0} := by
    ext a
    rw [(sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).exact_terms]
    have hcut : 0 < (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).cutoff :=
      sourcePrefixTruncation_positive _ _ _ _ _
    have hch : a ∈ (polyRawFamily A (.constant c)).tree.children t.sign t.band t.prefixValues ↔ a = 0 :=
      Iff.rfl
    rw [hch, Finset.mem_singleton]
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, ha ▸ hcut⟩⟩
  unfold polySubNonterminalTransitionRemainderJet
  rw [polySubBandScopedEval_constant_jet_eq]
  have hsum :
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
          t.prefixValues t.budget).terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band a.1 qp.1 z *
            (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
              (.constant c) (Fin.snoc t.prefixValues a.1) (hchild a.1 a.2)).jet qp.2 z).sum =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
          t.prefixValues t.budget).terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band a qp.1 z *
            (if qp.2 = [] then (if (Fin.snoc t.prefixValues a : Space (t.band.val + 1)) = 0 then c else 0) else 0)).sum := by
    rw [← Finset.sum_attach (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms]
    rfl
  rw [hsum, hterms, Finset.sum_singleton,
    wordSplits_transitionWeightJet_zero E_base t.sign t.band word z
      (fun u => if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)]
  have hsnoc : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h0
      funext i
      have hi : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) i.castSucc = (0 : ℝ) :=
        congrFun h0 i.castSucc
      simpa using hi
    · intro h0
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h0 j
        simpa using hj
  simp only [hsnoc, sub_self]

/-- Sub-polynomial terminal transition remainder jet for any sub-polynomial `q`
and any child term finset `terms`, fixing the ambient polynomial `p` and
refinement `hMO`. -/
def polySubTerminalTransitionRemainderJet (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band q t.prefixValues
    hparent).jet word z -
    ∑ c ∈ terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          complexIndependentJet qp.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
              (ordinaryProjection y))
            (T_base.input z)).sum

/-- At `q = p` and `terms = ((polyControlPlan A p D R).truncation t ht).terms`,
`polySubTerminalTransitionRemainderJet` is definitionally equal to
`polyBaseTerminalTransitionRemainderJet`. -/
theorem polySubTerminalTransitionRemainderJet_eq_base (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polyBaseTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t ht hlast word z =
      polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast p
        ((polyControlPlan A p D R).truncation t ht).terms
        (polyBandScopedEval_source_prefixes A p D R t.sign t.band t.prefixValues
          (polyControlPlan_parent_requested A p D R t ht))
        word z := rfl

/-- Restricting the child finset `terms` in `polySubTerminalTransitionRemainderJet`
to a subset `terms_sub ⊆ terms` does not change the remainder jet whenever every
`c ∈ terms \ terms_sub` is absent from `(polyRawFamily A q).tree.children t.sign t.band t.prefixValues`. -/
theorem polySubTerminalTransitionRemainderJet_subset_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (terms terms_sub : Finset ℝ)
    (hsub : terms_sub ⊆ terms)
    (habsent : ∀ c ∈ terms, c ∉ terms_sub →
      c ∉ (polyRawFamily A q).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      q terms hparent word z =
      polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
        q terms_sub hparent word z := by
  unfold polySubTerminalTransitionRemainderJet
  congr 1
  symm
  apply Finset.sum_subset hsub
  intro c hc hnot
  have hzero :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          complexIndependentJet qp.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
              (ordinaryProjection y))
            (T_base.input z)) =
      (wordSplits word).map (fun _ => (0 : ℂ)) := by
    apply List.map_congr_left
    intro qp _
    have hval0 : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A q t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
        (ordinaryProjection y)) = (0 : ComplexSpace (n + k) → ℂ) := by
      funext y
      exact congrFun (polyTerminalCoefficient_zero_of_absent_child A q t.sign t.band hlast
        t.prefixValues c (habsent c hc hnot)) (ordinaryProjection y)
    rw [hval0, congrFun (complexIndependentJet_zero qp.2) (T_base.input z), Pi.zero_apply, mul_zero]
  rw [hzero, list_map_zero_sum]

/-- At `q = .constant c`, `polySubTerminalTransitionRemainderJet` for any ambient
polynomial `p` vanishes identically. -/
theorem polySubTerminalTransitionRemainderJet_constant_eq_zero (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (c : ℂ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z = 0 := by
  have hterms : (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms = {0} := by
    ext a
    rw [(sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).exact_terms]
    have hcut : 0 < (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).cutoff :=
      sourcePrefixTruncation_positive _ _ _ _ _
    have hch : a ∈ (polyRawFamily A (.constant c)).tree.children t.sign t.band t.prefixValues ↔ a = 0 :=
      Iff.rfl
    rw [hch, Finset.mem_singleton]
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, ha ▸ hcut⟩⟩
  unfold polySubTerminalTransitionRemainderJet
  rw [polySubBandScopedEval_constant_jet_eq, hterms, Finset.sum_singleton]
  have hval : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A (.constant c) t.sign
      (castLeaf (PacketLabel.child t.band t.prefixValues 0) hlast)).value
      (ordinaryProjection y)) =
      fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0 := by
    funext y
    rw [polyTerminalCoefficient_constant_value]
    simp only [castLeaf_eq_zero_iff (PacketLabel.child t.band t.prefixValues 0) hlast]
    rfl
  rw [hval]
  have hjet : ∀ u : List (ComplexDerivativeSlot (n + k)),
      complexIndependentJet u
        (fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0)
        (T_base.input z) =
      if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0 := by
    intro u
    by_cases hu : u = []
    · subst hu
      rfl
    · rw [ite_eq_right hu]
      exact complexIndependentJet_const u _ (T_base.input z) hu
  have hcongr :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band 0 qp.1 z *
          complexIndependentJet qp.2
            (fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0)
            (T_base.input z)) =
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band 0 qp.1 z *
          (if qp.2 = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)) := by
    apply List.map_congr_left
    intro qp _
    rw [hjet qp.2]
  rw [hcongr,
    wordSplits_transitionWeightJet_zero E_base t.sign t.band word z
      (fun u => if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)]
  have hsnoc : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h0
      funext i
      have hi : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) i.castSucc = (0 : ℝ) :=
        congrFun h0 i.castSucc
      simpa using hi
    · intro h0
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h0 j
        simpa using hj
  simp only [hsnoc, sub_self]

theorem ordinaryCoefficient_jet_differentiable {c : ComplexOrdinaryGerm b}
    (O : OrdinaryCoefficient n b c) :
    ∀ u (y : ComplexSpace (n + k)), y ∈ ordinaryProjection ⁻¹' O.domain →
      DifferentiableAt ℝ (complexIndependentJet u (fun x => O.value (ordinaryProjection x))) y :=
  smooth_jets_differentiable _ _ ((ordinaryLifted Unit k O).domain_open ())
    ((ordinaryLifted Unit k O).smooth ())

theorem ordinaryCoefficientAdd_jet_eq {c₁ c₂ : ComplexOrdinaryGerm b}
    (O₁ : OrdinaryCoefficient n b c₁) (O₂ : OrdinaryCoefficient n b c₂)
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx₁ : ordinaryProjection x ∈ O₁.domain)
    (hx₂ : ordinaryProjection x ∈ O₂.domain) :
    complexIndependentJet w (fun y => (ordinaryCoefficientAdd O₁ O₂).value (ordinaryProjection y)) x =
      complexIndependentJet w (fun y => O₁.value (ordinaryProjection y)) x +
      complexIndependentJet w (fun y => O₂.value (ordinaryProjection y)) x :=
  complexIndependentJet_add_all w
    (fun y => O₁.value (ordinaryProjection y))
    (fun y => O₂.value (ordinaryProjection y))
    (ordinaryProjection ⁻¹' (O₁.domain ∩ O₂.domain))
    ((ordinaryLifted Unit k (ordinaryCoefficientAdd O₁ O₂)).domain_open ())
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₁ u y hy.1)
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₂ u y hy.2)
    x ⟨hx₁, hx₂⟩

theorem ordinaryCoefficientMul_jet_eq {c₁ c₂ : ComplexOrdinaryGerm b}
    (O₁ : OrdinaryCoefficient n b c₁) (O₂ : OrdinaryCoefficient n b c₂)
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx₁ : ordinaryProjection x ∈ O₁.domain)
    (hx₂ : ordinaryProjection x ∈ O₂.domain) :
    complexIndependentJet w (fun y => (ordinaryCoefficientMul O₁ O₂).value (ordinaryProjection y)) x =
      ((wordSplits w).map fun uv =>
        complexIndependentJet uv.1 (fun y => O₁.value (ordinaryProjection y)) x *
          complexIndependentJet uv.2 (fun y => O₂.value (ordinaryProjection y)) x).sum :=
  complexIndependentJet_mul_all_explicit w
    (fun y => O₁.value (ordinaryProjection y))
    (fun y => O₂.value (ordinaryProjection y))
    (ordinaryProjection ⁻¹' (O₁.domain ∩ O₂.domain))
    ((ordinaryLifted Unit k (ordinaryCoefficientMul O₁ O₂)).domain_open ())
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₁ u y hy.1)
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₂ u y hy.2)
    x ⟨hx₁, hx₂⟩

theorem ordinaryCoefficientSum_jet_eq {ι : Type} [Fintype ι]
    {c : ι → ComplexOrdinaryGerm b}
    (O : ∀ i, OrdinaryCoefficient n b (c i))
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx : ∀ i, ordinaryProjection x ∈ (O i).domain) :
    complexIndependentJet w (fun y => (ordinaryCoefficientSum O).value (ordinaryProjection y)) x =
      ∑ i : ι,
        complexIndependentJet w (fun y => (O i).value (ordinaryProjection y)) x :=
  complexIndependentJet_finsum Finset.univ
    (fun i y => (O i).value (ordinaryProjection y))
    (ordinaryProjection ⁻¹' (⋂ i, (O i).domain))
    ((ordinaryLifted Unit k (ordinaryCoefficientSum O)).domain_open ())
    (fun i _ u y hy => ordinaryCoefficient_jet_differentiable (O i) u y (Set.mem_iInter.mp hy i))
    w x (Set.mem_iInter.mpr hx)

theorem polyTerminalCoefficient_mul_jet_eq (A : PacketTuple C s)
    (f g : PacketPolynomial s) (sign : Bool) (ν : Space m)
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx : ordinaryProjection x ∈ (polyTerminalCoefficient A (.mul f g) sign ν).domain) :
    complexIndependentJet w
      (fun y => (polyTerminalCoefficient A (.mul f g) sign ν).value (ordinaryProjection y)) x =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign (Fin.last m) ν,
        ((wordSplits w).map fun uv =>
          complexIndependentJet uv.1
            (fun y => (polyTerminalCoefficient A f sign fib.val.1).value (ordinaryProjection y)) x *
          complexIndependentJet uv.2
            (fun y => (polyTerminalCoefficient A g sign fib.val.2).value (ordinaryProjection y)) x).sum := by
  classical
  let F := polyRawFamily A f
  let G := polyRawFamily A g
  have hmem : ∀ q : RawProductIndex F G sign (Fin.last m) ν,
      ordinaryProjection x ∈ (polyTerminalCoefficient A f sign q.val.1).domain ∧
      ordinaryProjection x ∈ (polyTerminalCoefficient A g sign q.val.2).domain :=
    fun q => Set.mem_iInter.mp hx q
  have hsum := ordinaryCoefficientSum_jet_eq
    (fun q : RawProductIndex F G sign (Fin.last m) ν =>
      ordinaryCoefficientMul
        (polyTerminalCoefficient A f sign q.val.1)
        (polyTerminalCoefficient A g sign q.val.2))
    w (fun q => hmem q)
  have hval : (fun y : ComplexSpace (n + k) =>
      (polyTerminalCoefficient A (.mul f g) sign ν).value (ordinaryProjection y)) =
      (fun y : ComplexSpace (n + k) =>
        (ordinaryCoefficientSum fun q : RawProductIndex F G sign (Fin.last m) ν =>
          ordinaryCoefficientMul
            (polyTerminalCoefficient A f sign q.val.1)
            (polyTerminalCoefficient A g sign q.val.2)).value (ordinaryProjection y)) := rfl
  rw [hval, hsum]
  apply Finset.sum_congr rfl
  intro q _
  exact ordinaryCoefficientMul_jet_eq
    (polyTerminalCoefficient A f sign q.val.1)
    (polyTerminalCoefficient A g sign q.val.2)
    w (hmem q).1 (hmem q).2

theorem polyTerminalCoefficient_input_value_of_mem_children (A : PacketTuple C s)
    (e : Fin s) (sign : Bool) (j : Fin m) (hlast : j.val + 1 = m)
    (α : Space j.val) (a : ℝ)
    (hmem : a ∈ (A.core e).tree.children sign j α) :
    (polyTerminalCoefficient A (.input e) sign (castLeaf (PacketLabel.child j α a) hlast)).value =
      ((A.core e).coefficient sign (castLeaf (PacketLabel.child j α a) hlast)).value := by
  funext y
  have hnot : ¬ (∃ j' : Fin m, j'.val + 1 = m ∧
      (castLeaf (PacketLabel.child j α a) hlast) j' ∉
        (A.core e).tree.children sign j'
          (PacketLabel.takePrefix (castLeaf (PacketLabel.child j α a) hlast) j')) := by
    rintro ⟨j', hj'last, hj'not⟩
    have hj' : j = j' := Fin.ext (by omega)
    subst hj'
    rw [castLeaf_child j α a hlast, castLeaf_child_prefix j α a hlast] at hj'not
    exact hj'not hmem
  unfold polyTerminalCoefficient ordinaryCoefficientRewrite ordinaryVanishOn
  dsimp only
  exact ite_eq_right hnot

/-- At `q = .add f g`, `polySubTerminalTransitionRemainderJet` over any child
finset `terms` splits into the sum of the `f` and `g` remainders over `terms`
whenever `T_base.ordinary.value z` lies in the terminal coefficient domains of
`f` and `g` for every `c ∈ terms`. -/
theorem polySubTerminalTransitionRemainderJet_add_same_terms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.add f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      (.add f g) terms hparent word z =
      polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
        f terms (fun β hβ => hparent β (Finset.mem_union_left _ hβ)) word z +
      polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
        g terms (fun β hβ => hparent β (Finset.mem_union_right _ hβ)) word z := by
  unfold polySubTerminalTransitionRemainderJet
  rw [polySubBandScopedEval_add_jet_eq]
  have hsum :
      ∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A (.add f g) t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              (T_base.input z)).sum =
      (∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A f t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              (T_base.input z)).sum) +
      (∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A g t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              (T_base.input z)).sum) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    rw [← list_map_add_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    have hdom_c := hdom c hc
    rw [← ordinaryProjection_test_input T_base z] at hdom_c
    let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
    refine Eq.trans ?_ (mul_add _ _ _)
    exact congrArg (transitionWeightJet E_base t.sign t.band c qp.1 z * ·)
      (ordinaryCoefficientAdd_jet_eq
        (polyTerminalCoefficient A f t.sign ν)
        (polyTerminalCoefficient A g t.sign ν)
        qp.2 hdom_c.1 hdom_c.2)
  rw [hsum]
  ring

/-- At `q = .add f g` and `terms = (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree ...).terms`,
`polySubTerminalTransitionRemainderJet` decomposes into the sum of the `f` and `g`
remainders over their respective `sourcePrefixTruncation` finsets. -/
theorem polySubTerminalTransitionRemainderJet_add_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hdom : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.add f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      (.add f g)
      (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z =
      polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ)) word z +
      polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ)) word z := by
  rw [polySubTerminalTransitionRemainderJet_add_same_terms A evalMap p D R Q_base hMO E_base
    t hlast f g _ hparent word hdom]
  congr 1
  · exact polySubTerminalTransitionRemainderJet_subset_eq A evalMap p D R Q_base hMO E_base t hlast f
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_left)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ word z
  · exact polySubTerminalTransitionRemainderJet_subset_eq A evalMap p D R Q_base hMO E_base t hlast g
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_right)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ word z

private theorem packetLabel_eq_leaf' (α : PacketLabel m) (h : α.1.val = m) :
    α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

private theorem liftedEvaluation_jet_of_label_eq {C' : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C' T') (sign : Bool) {α β : PacketLabel m} (h : α = β)
    {z : ℂ} (hz : z ∈ E.domain sign β)
    (r : RepresentativeAt (C'.raw sign β) (E.raw sign β).lift (T'.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign α).jet word z =
      complexIndependentJet word ((C'.raw sign β).value r.representative) (T'.input z) := by
  subst h
  exact evaluation_jet_at_representative (E.raw sign α) hz r word

/-- At `q = .input e`, `polySubTerminalTransitionRemainderJet` for any ambient
polynomial `p` reduces to `transitionRemainderJet` of the prepared input evaluation
`(evalMap e).evaluateOverlay ... E_base`. -/
theorem polySubTerminalTransitionRemainderJet_input_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (e : Fin s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain)
    (hchildD : ∀ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms,
      z ∈ ((evalMap e).evaluateOverlay
        (((commonSourcePreparation { A with evaluationMap := evalMap }
          (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
        E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c))
    (hdom : ∀ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms,
      T_base.ordinary.value z ∈
        ((A.core e).coefficient t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      (.input e)
      (sourcePrefixTruncation (polyRawFamily A (.input e)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms word z := by
  let E_e := (evalMap e).evaluateOverlay
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
    E_base
  unfold polySubTerminalTransitionRemainderJet transitionRemainderJet
  rw [polySubBandScopedEval_input_jet_eq A evalMap p D R Q_base hMO E_base
    t.sign t.band e t.prefixValues hparent word z]
  change _ - ∑ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms, _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  rw [← transitionWeightJet_evaluateWeaken_eq (evalMap e) (A.logarithm e)
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
    E_base t.sign t.band c qp.1 hz]
  congr 1
  have hmem : c ∈ (A.core e).tree.children t.sign t.band t.prefixValues :=
    (((sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).1
  let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
  have hval_eq : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A (.input e) t.sign ν).value (ordinaryProjection y)) =
      (fun y : ComplexSpace (n + k) => ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) := by
    funext y
    exact congrFun (polyTerminalCoefficient_input_value_of_mem_children A e t.sign t.band hlast
      t.prefixValues c hmem) (ordinaryProjection y)
  have hleaf : PacketLabel.child t.band t.prefixValues c = PacketLabel.leaf m ν :=
    packetLabel_eq_leaf' (PacketLabel.child t.band t.prefixValues c) hlast
  have hchild_leaf : z ∈ E_e.domain t.sign (PacketLabel.leaf m ν) :=
    hleaf ▸ hchildD c hc
  obtain ⟨r⟩ := (E_e.raw t.sign (PacketLabel.leaf m ν)).sample_representative hchild_leaf
  have hjet_r : (E_e.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z =
      complexIndependentJet qp.2
        (((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative)
        (T_base.input z) :=
    liftedEvaluation_jet_of_label_eq E_e t.sign hleaf hchild_leaf r qp.2
  have hord : ordinaryProjection (T_base.input z) ∈ ((A.core e).coefficient t.sign ν).domain := by
    rw [ordinaryProjection_test_input T_base z]
    exact hdom c hc
  have hev : (fun y => ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) =ᶠ[nhds (T_base.input z)]
      ((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative := by
    filter_upwards [(((A.core e).raw t.sign (PacketLabel.leaf m ν)).domain_open r.representative).mem_nhds r.contains,
      (((ordinaryLifted Unit k ((A.core e).coefficient t.sign ν)).domain_open ()).mem_nhds hord)] with y hyr hyc
    exact ((A.core e).terminal_identity t.sign ν r.representative y hyr hyc).symm
  exact (congrArg (fun f => complexIndependentJet qp.2 f (T_base.input z)) hval_eq).trans
    (((Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hev qp.2).self_of_nhds).trans hjet_r.symm)

/-- For any transition `t ∈ (polyControlPlan A p D R).working.transitions` at the
terminal band `hlast : t.band.val + 1 = m`, any child
`c ∈ ((polyControlPlan A p D R).truncation t ht).terms`, and any point
`z ∈ (T_base.geometry.room t.sign t.band).domain`, `T_base.ordinary.value z`
lies in `(polyTerminalCoefficient A p t.sign (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain`. -/
theorem polyControlPlan_terminal_child_ordinary_in_domain (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    {c : ℝ} (hc : c ∈ ((polyControlPlan A p D R).truncation t ht).terms)
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    T_base.ordinary.value z ∈
      (polyTerminalCoefficient A p t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain := by
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := (polyControlPlan A p D R).working
  have hSQ : S.Refines Q_base := (M.refines S).trans hMO
  rcases hSQ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hordQ : T_base.ordinary.value z ∈ Q_base.ordinary.larger :=
    (T_base.room_ordinary_range hz).2
  have hordS : T_base.ordinary.value z ∈ (polyOrdinaryWorkingRoom A p D (withZeros C R)).larger :=
    hlarger hordQ
  have huses : T_base.ordinary.value z ∈ polyTerminalUsesDomain A p (polyPlanAllUses A p D (withZeros C R)) :=
    polyOrdinaryWorkingRoom_larger_subset_terminal A p D (withZeros C R) hordS
  let u : PacketDomainUse m :=
    { sign := t.sign
      label := PacketLabel.child t.band t.prefixValues c
      backgroundNode := none
      owner := t.band
      region := .fringe }
  have hu : u ∈ polyPlanAllUses A p D (withZeros C R) := (polyControlPlan A p D R).child_use t ht c hc
  have huse : T_base.ordinary.value z ∈ polyTerminalUseDomain A p u :=
    polyTerminalUsesDomain_subset_of_mem A p hu huses
  have hβ : u.label.1.val = m := hlast
  unfold polyTerminalUseDomain at huse
  dsimp only [u] at huse
  rw [dite_eq_left hβ] at huse
  exact huse

/-- For any transition `t ∈ (polyControlPlan A p D R).working.transitions`, any child
`c ∈ ((polyControlPlan A p D R).truncation t ht).terms`, any source prefix
`β ∈ polyRawSourcePrefixes A t.sign p (PacketLabel.child t.band t.prefixValues c).1 (PacketLabel.child t.band t.prefixValues c).2`,
and any fringe point `z ∈ (T_base.geometry.room t.sign t.band).fringe`, every prepared
input evaluation `(evalMap e).evaluateOverlay ... E_base` covers `z` at
`⟨(PacketLabel.child t.band t.prefixValues c).1, β⟩`. -/
theorem polyControlPlan_child_source_in_domain (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (e : Fin s)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    {c : ℝ} (hc : c ∈ ((polyControlPlan A p D R).truncation t ht).terms)
    {β : Space (PacketLabel.child t.band t.prefixValues c).1.val}
    (hβ : β ∈ polyRawSourcePrefixes A t.sign p
      (PacketLabel.child t.band t.prefixValues c).1
      (PacketLabel.child t.band t.prefixValues c).2)
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base z) :
    z ∈ ((evalMap e).evaluateOverlay
      (((commonSourcePreparation { A with evaluationMap := evalMap }
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
      E_base).domain t.sign ⟨(PacketLabel.child t.band t.prefixValues c).1, β⟩ := by
  let S := (polyControlPlan A p D R).working
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
  let v : PacketDomainUse m :=
    { sign := t.sign
      label := PacketLabel.child t.band t.prefixValues c
      backgroundNode := none
      owner := t.band
      region := .fringe }
  have hv : v ∈ S.domainUses := (polyControlPlan A p D R).child_use t ht c hc
  let u : PacketDomainUse m := { v with label := ⟨v.label.1, β⟩ }
  have hsource : u ∈ polySourceDomainUses A p S.domainUses := by
    apply List.mem_flatMap.mpr
    refine ⟨v, hv, ?_⟩
    exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩
  have hreq : u ∈ R_src.domainUses :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (polySourceDomainUses_mono A p (polyTransitionClosure_refines A p S).2.2.2.1 u hsource)))
  exact reads e _ _ (Or.inr ⟨u, hreq, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩)

/-- For `p = .input e`, `polyBaseTerminalTransitionRemainderJet` at any fringe point
`z ∈ (T_base.geometry.room t.sign t.band).fringe` reduces directly to
`transitionRemainderJet` of the prepared input evaluation `(evalMap e).evaluateOverlay ... E_base`. -/
theorem polyBaseTerminalTransitionRemainderJet_input_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (e : Fin s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.input e)).prepare
      (polyControlPlan A (.input e) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.input e) D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap (.input e) (polyControlPlan A (.input e) D R).working Q_base hMO E_base z) :
    polyBaseTerminalTransitionRemainderJet A evalMap (.input e) D R Q_base hMO E_base t ht hlast word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A (.input e) (polyTransitionClosure A (.input e) (polyControlPlan A (.input e) D R).working))).source e).trans hMO)
          E_base)
        t ((polyControlPlan A (.input e) D R).truncation t ht).terms word z := by
  exact polySubTerminalTransitionRemainderJet_input_eq A evalMap (.input e) D R Q_base hMO E_base
    t hlast e
    (polyBandScopedEval_source_prefixes A (.input e) D R t.sign t.band t.prefixValues
      (polyControlPlan_parent_requested A (.input e) D R t ht))
    word hz.1
    (fun c hc => polyControlPlan_child_source_in_domain A evalMap (.input e) D R Q_base hMO E_base
      e t ht hc (Finset.mem_singleton_self _) hz reads)
    (fun c hc => polyControlPlan_terminal_child_ordinary_in_domain A evalMap (.input e) D R Q_base
      hMO t ht hlast hc hz.1)

/-- For `p = .add f g`, `polyBaseTerminalTransitionRemainderJet` at any point
`z ∈ (T_base.geometry.room t.sign t.band).domain` splits into the sum of
`polySubTerminalTransitionRemainderJet` for `f` and `g` with their own canonical
`sourcePrefixTruncation` child finsets. -/
theorem polyBaseTerminalTransitionRemainderJet_add_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (f g : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.add f g)).prepare
      (polyControlPlan A (.add f g) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.add f g) D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    polyBaseTerminalTransitionRemainderJet A evalMap (.add f g) D R Q_base hMO E_base t ht hlast word z =
      polySubTerminalTransitionRemainderJet A evalMap (.add f g) D R Q_base hMO E_base t hlast
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign t.band t.prefixValues
          (polyControlPlan_parent_requested A (.add f g) D R t ht) β
          (Finset.mem_union_left _ hβ))
        word z +
      polySubTerminalTransitionRemainderJet A evalMap (.add f g) D R Q_base hMO E_base t hlast
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign t.band t.prefixValues
          (polyControlPlan_parent_requested A (.add f g) D R t ht) β
          (Finset.mem_union_right _ hβ))
        word z := by
  exact polySubTerminalTransitionRemainderJet_add_eq A evalMap (.add f g) D R Q_base hMO E_base
    t hlast f g
    (polyBandScopedEval_source_prefixes A (.add f g) D R t.sign t.band t.prefixValues
      (polyControlPlan_parent_requested A (.add f g) D R t ht))
    word
    (fun c hc => polyControlPlan_terminal_child_ordinary_in_domain A evalMap (.add f g) D R Q_base
      hMO t ht hlast hc hz)

/-- For `p = .add f g`, `polyBaseNonterminalTransitionRemainderJet` at any fringe point
`z ∈ (T_base.geometry.room t.sign t.band).fringe` splits into the sum of
`polySubNonterminalTransitionRemainderJet` for `f` and `g` with their own canonical
`sourcePrefixTruncation` child finsets. -/
theorem polyBaseNonterminalTransitionRemainderJet_add_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (f g : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.add f g)).prepare
      (polyControlPlan A (.add f g) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.add f g) D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap (.add f g) (polyControlPlan A (.add f g) D R).working Q_base hMO E_base z) :
    polyBaseNonterminalTransitionRemainderJet A evalMap (.add f g) D R Q_base hMO E_base t ht h word z =
      polySubNonterminalTransitionRemainderJet A evalMap (.add f g) D R Q_base hMO E_base t h
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign t.band t.prefixValues
          (polyControlPlan_parent_requested A (.add f g) D R t ht) β
          (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign
          ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c)
          (polyControlPlan_child_label A (.add f g) D R t ht c
            (sourcePrefixTruncation_terms_subset Set.subset_union_left hc))
          β (Finset.mem_union_left _ hβ))
        word z +
      polySubNonterminalTransitionRemainderJet A evalMap (.add f g) D R Q_base hMO E_base t h
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign t.band t.prefixValues
          (polyControlPlan_parent_requested A (.add f g) D R t ht) β
          (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign
          ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c)
          (polyControlPlan_child_label A (.add f g) D R t ht c
            (sourcePrefixTruncation_terms_subset Set.subset_union_right hc))
          β (Finset.mem_union_right _ hβ))
        word z := by
  exact polySubNonterminalTransitionRemainderJet_add_eq A evalMap (.add f g) D R Q_base hMO E_base
    t h f g
    (polyBandScopedEval_source_prefixes A (.add f g) D R t.sign t.band t.prefixValues
      (polyControlPlan_parent_requested A (.add f g) D R t ht))
    (fun c hc => polyBandScopedEval_source_prefixes A (.add f g) D R t.sign
      ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c)
      (polyControlPlan_child_label A (.add f g) D R t ht c hc))
    word
    (polyOperandBand_next A evalMap (.add f g) (polyControlPlan A (.add f g) D R).working Q_base hMO E_base t h hz reads)

/-- At `q = .mul f g`, `polySubNonterminalTransitionRemainderJet` expands both the
parent raw jet and each child raw jet into sums over `RawProductIndex` and `wordSplits`. -/
theorem polySubNonterminalTransitionRemainderJet_mul_expand (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base t.sign t.band)
    (hz' : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base
      t.sign ⟨t.band.val + 1, h⟩) :
    polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      (.mul f g) terms hparent hchild word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum -
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (⟨t.band.val + 1, h⟩ : Fin m).castSucc (Fin.snoc t.prefixValues c.1),
              ((wordSplits qp.2).map fun uv =>
                (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
                  f fib_c.val.1
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_left _ hβ⟩))).jet uv.1 z *
                (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
                  g fib_c.val.2
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_right _ hβ⟩))).jet uv.2 z).sum).sum := by
  unfold polySubNonterminalTransitionRemainderJet
  rw [polySubBandScopedEval_mul_jet_eq A evalMap p D R Q_base hMO E_base
    t.sign t.band f g t.prefixValues hparent word hz]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [polySubBandScopedEval_mul_jet_eq A evalMap p D R Q_base hMO E_base
    t.sign ⟨t.band.val + 1, h⟩ f g (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2) qp.2 hz']

/-- At `q = .mul f g`, `polySubTerminalTransitionRemainderJet` expands both the
parent raw jet and each leaf coefficient jet into sums over `RawProductIndex` and `wordSplits`. -/
theorem polySubTerminalTransitionRemainderJet_mul_expand (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base t.sign t.band)
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.mul f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      (.mul f g) terms hparent word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum -
      ∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (Fin.last m) (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast),
              ((wordSplits qp.2).map fun uv =>
                complexIndependentJet uv.1
                  (fun y => (polyTerminalCoefficient A f t.sign fib_c.val.1).value
                    (ordinaryProjection y))
                  (T_base.input z) *
                complexIndependentJet uv.2
                  (fun y => (polyTerminalCoefficient A g t.sign fib_c.val.2).value
                    (ordinaryProjection y))
                  (T_base.input z)).sum).sum := by
  unfold polySubTerminalTransitionRemainderJet
  rw [polySubBandScopedEval_mul_jet_eq A evalMap p D R Q_base hMO E_base
    t.sign t.band f g t.prefixValues hparent word hz]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  congr 1
  have hord : ordinaryProjection (T_base.input z) ∈
      (polyTerminalCoefficient A (.mul f g) t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain := by
    rw [ordinaryProjection_test_input T_base z]
    exact hdom c hc
  exact polyTerminalCoefficient_mul_jet_eq A f g t.sign
    (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast) qp.2 hord

/-- For `p = .mul f g`, `polyBaseNonterminalTransitionRemainderJet` expands both the
parent raw jet and each child raw jet into sums over `RawProductIndex` and `wordSplits`. -/
theorem polyBaseNonterminalTransitionRemainderJet_mul_expand (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (f g : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.mul f g)).prepare
      (polyControlPlan A (.mul f g) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.mul f g) D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap (.mul f g) (polyControlPlan A (.mul f g) D R).working Q_base hMO E_base z) :
    polyBaseNonterminalTransitionRemainderJet A evalMap (.mul f g) D R Q_base hMO E_base
      t ht h word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap (.mul f g) D R Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign t.band t.prefixValues
              (polyControlPlan_parent_requested A (.mul f g) D R t ht)
              β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap (.mul f g) D R Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign t.band t.prefixValues
              (polyControlPlan_parent_requested A (.mul f g) D R t ht)
              β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum -
      ∑ c ∈ ((polyControlPlan A (.mul f g) D R).truncation t ht).terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (⟨t.band.val + 1, h⟩ : Fin m).castSucc (Fin.snoc t.prefixValues c.1),
              ((wordSplits qp.2).map fun uv =>
                (polySubBandScopedEval A evalMap (.mul f g) D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
                  f fib_c.val.1
                  (fun β hβ => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign
                    ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c.1)
                    (polyControlPlan_child_label A (.mul f g) D R t ht c.1 c.2)
                    β (Finset.mem_biUnion.mpr ⟨fib_c.val, fib_c.property, Finset.mem_union_left _ hβ⟩))).jet uv.1 z *
                (polySubBandScopedEval A evalMap (.mul f g) D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
                  g fib_c.val.2
                  (fun β hβ => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign
                    ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c.1)
                    (polyControlPlan_child_label A (.mul f g) D R t ht c.1 c.2)
                    β (Finset.mem_biUnion.mpr ⟨fib_c.val, fib_c.property, Finset.mem_union_right _ hβ⟩))).jet uv.2 z).sum).sum := by
  exact polySubNonterminalTransitionRemainderJet_mul_expand A evalMap (.mul f g) D R Q_base hMO E_base
    t h f g ((polyControlPlan A (.mul f g) D R).truncation t ht).terms
    (polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign t.band t.prefixValues
      (polyControlPlan_parent_requested A (.mul f g) D R t ht))
    (fun c hc => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign
      ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c)
      (polyControlPlan_child_label A (.mul f g) D R t ht c hc))
    word
    (polyOperandBand_mem A evalMap (.mul f g) (polyControlPlan A (.mul f g) D R).working Q_base hMO E_base
      t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) reads)
    (polyOperandBand_next A evalMap (.mul f g) (polyControlPlan A (.mul f g) D R).working Q_base hMO E_base t h hz reads)

/-- For `p = .mul f g`, `polyBaseTerminalTransitionRemainderJet` expands both the
parent raw jet and each leaf coefficient jet into sums over `RawProductIndex` and `wordSplits`. -/
theorem polyBaseTerminalTransitionRemainderJet_mul_expand (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (f g : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } (.mul f g)).prepare
      (polyControlPlan A (.mul f g) D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A (.mul f g) D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap (.mul f g) (polyControlPlan A (.mul f g) D R).working Q_base hMO E_base t.sign t.band) :
    polyBaseTerminalTransitionRemainderJet A evalMap (.mul f g) D R Q_base hMO E_base
      t ht hlast word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap (.mul f g) D R Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign t.band t.prefixValues
              (polyControlPlan_parent_requested A (.mul f g) D R t ht)
              β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap (.mul f g) D R Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign t.band t.prefixValues
              (polyControlPlan_parent_requested A (.mul f g) D R t ht)
              β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum -
      ∑ c ∈ ((polyControlPlan A (.mul f g) D R).truncation t ht).terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (Fin.last m) (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast),
              ((wordSplits qp.2).map fun uv =>
                complexIndependentJet uv.1
                  (fun y => (polyTerminalCoefficient A f t.sign fib_c.val.1).value
                    (ordinaryProjection y))
                  (T_base.input z) *
                complexIndependentJet uv.2
                  (fun y => (polyTerminalCoefficient A g t.sign fib_c.val.2).value
                    (ordinaryProjection y))
                  (T_base.input z)).sum).sum := by
  exact polySubTerminalTransitionRemainderJet_mul_expand A evalMap (.mul f g) D R Q_base hMO E_base
    t hlast f g ((polyControlPlan A (.mul f g) D R).truncation t ht).terms
    (polyBandScopedEval_source_prefixes A (.mul f g) D R t.sign t.band t.prefixValues
      (polyControlPlan_parent_requested A (.mul f g) D R t ht))
    word hz
    (fun c hc => polyControlPlan_terminal_child_ordinary_in_domain A evalMap (.mul f g) D R Q_base hMO
      t ht hlast hc hz.1)

/-- Extending a prefix `α : Space j.val` by `c : ℝ` via `Fin.snoc α c` is a
reachable raw prefix of `T` if and only if `α` is a reachable raw prefix of `T`
and `c ∈ T.children sign j α`. -/
theorem reachableRawPrefix_snoc_iff (T : PacketTree m n b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m) :
    reachableRawPrefix T sign hd (Fin.snoc α c) ↔
      reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α ∧ c ∈ T.children sign j α := by
  constructor
  · intro h
    have hinit := reachableRawPrefix_init T sign h
    have hlast := reachableRawPrefix_last T sign h
    rw [Fin.init_snoc, Fin.snoc_last] at hlast
    rw [Fin.init_snoc] at hinit
    exact ⟨hinit, hlast⟩
  · rintro ⟨hα, hc⟩ i
    refine Fin.lastCases ?_ ?_ i
    · change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈
        T.children sign j (Fin.init (Fin.snoc α c : Space (j.val + 1)))
      simpa only [Fin.snoc_last, Fin.init_snoc] using hc
    · intro i₀
      change (Fin.snoc α c : Space (j.val + 1)) i₀.castSucc ∈
        T.children sign ⟨i₀.val, lt_of_lt_of_le i₀.castSucc.isLt hd⟩
          (fun l : Fin i₀.val => Fin.init (Fin.snoc α c : Space (j.val + 1)) ⟨l.val, lt_trans l.isLt i₀.isLt⟩)
      simpa only [Fin.snoc_castSucc, Fin.init_snoc] using hα i₀

/-- A pair of extended prefixes `(Fin.snoc p_f c_f, Fin.snoc p_g c_g)` belongs to
`rawPrefixProductFiber T U sign hd (Fin.snoc α c)` if and only if `(p_f, p_g)`
belongs to `rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) α`,
`c_f ∈ T.children sign j p_f`, `c_g ∈ U.children sign j p_g`, and `c_f + c_g = c`. -/
theorem rawPrefixProductFiber_snoc_iff (T U : PacketTree m n b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m)
    (p_f p_g : Space j.val) (c_f c_g : ℝ) :
    (Fin.snoc p_f c_f, Fin.snoc p_g c_g) ∈ rawPrefixProductFiber T U sign hd (Fin.snoc α c) ↔
      (p_f, p_g) ∈ rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) α ∧
      c_f ∈ T.children sign j p_f ∧ c_g ∈ U.children sign j p_g ∧ c_f + c_g = c := by
  constructor
  · rintro ⟨hf, hg, hsum⟩
    obtain ⟨hf', hcf⟩ := (reachableRawPrefix_snoc_iff T sign j p_f c_f hd).mp hf
    obtain ⟨hg', hcg⟩ := (reachableRawPrefix_snoc_iff U sign j p_g c_g hd).mp hg
    have hsum_α : p_f + p_g = α := by
      funext i
      have hi := congrFun hsum i.castSucc
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi
    have hsum_c : c_f + c_g = c := by
      have hl := congrFun hsum (Fin.last j.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using hl
    exact ⟨⟨hf', hg', hsum_α⟩, hcf, hcg, hsum_c⟩
  · rintro ⟨⟨hf, hg, hsum_α⟩, hcf, hcg, hsum_c⟩
    refine ⟨(reachableRawPrefix_snoc_iff T sign j p_f c_f hd).mpr ⟨hf, hcf⟩,
      (reachableRawPrefix_snoc_iff U sign j p_g c_g hd).mpr ⟨hg, hcg⟩, ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Pi.add_apply, Fin.snoc_last, hsum_c]
    · intro i₀
      have hi := congrFun hsum_α i₀
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi

/-- Triangle-inequality bound for `polySubNonterminalTransitionRemainderJet` at `.mul f g`
from `polySubNonterminalTransitionRemainderJet_mul_expand`. -/
theorem polySubNonterminalTransitionRemainderJet_mul_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base t.sign t.band)
    (hz' : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base
      t.sign ⟨t.band.val + 1, h⟩) :
    ‖polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      (.mul f g) terms hparent hchild word z‖ ≤
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ‖((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum‖ +
      ∑ c ∈ terms.attach,
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (⟨t.band.val + 1, h⟩ : Fin m).castSucc (Fin.snoc t.prefixValues c.1),
              ((wordSplits qp.2).map fun uv =>
                (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
                  f fib_c.val.1
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_left _ hβ⟩))).jet uv.1 z *
                (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign ⟨t.band.val + 1, h⟩
                  g fib_c.val.2
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_right _ hβ⟩))).jet uv.2 z).sum).sum‖ := by
  rw [polySubNonterminalTransitionRemainderJet_mul_expand A evalMap p D R Q_base hMO E_base
    t h f g terms hparent hchild word hz hz']
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

/-- Triangle-inequality bound for `polySubTerminalTransitionRemainderJet` at `.mul f g`
from `polySubTerminalTransitionRemainderJet_mul_expand`. -/
theorem polySubTerminalTransitionRemainderJet_mul_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base t.sign t.band)
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.mul f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    ‖polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      (.mul f g) terms hparent word z‖ ≤
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ‖((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p D R Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum‖ +
      ∑ c ∈ terms,
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (Fin.last m) (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast),
              ((wordSplits qp.2).map fun uv =>
                complexIndependentJet uv.1
                  (fun y => (polyTerminalCoefficient A f t.sign fib_c.val.1).value
                    (ordinaryProjection y))
                  (T_base.input z) *
                complexIndependentJet uv.2
                  (fun y => (polyTerminalCoefficient A g t.sign fib_c.val.2).value
                    (ordinaryProjection y))
                  (T_base.input z)).sum).sum‖ := by
  rw [polySubTerminalTransitionRemainderJet_mul_expand A evalMap p D R Q_base hMO E_base
    t hlast f g terms hparent word hz hdom]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))


/-- Number of non-constant additive summands (`.input` or `.mul`) in a
`PacketPolynomial`. -/
def polyAddTermCount : PacketPolynomial s → ℕ
  | .constant _ => 0
  | .input _ => 1
  | .add f g => polyAddTermCount f + polyAddTermCount g
  | .mul _ _ => 1

/-- Invariants stating that `q` is an additive sub-summand of `p` at `(sign, j, α)`. -/
structure PolySubAdditiveOf (A : PacketTuple C s) (p q : PacketPolynomial s)
    (sign : Bool) (j : Fin m) (α : Space j.val) : Prop where
  children_subset :
    (polyRawFamily A q).tree.children sign j α ⊆ (polyRawFamily A p).tree.children sign j α
  prefixes_subset :
    ∀ d (β : Space d.val), polyRawSourcePrefixes A sign q d β ⊆ polyRawSourcePrefixes A sign p d β
  domain_subset :
    ∀ ν : Space m,
      (polyTerminalCoefficient A p sign ν).domain ⊆ (polyTerminalCoefficient A q sign ν).domain
  uses_subset :
    ∀ e, q.UsesInput e → p.UsesInput e

theorem PolySubAdditiveOf.refl (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    PolySubAdditiveOf A p p sign j α where
  children_subset := Set.Subset.rfl
  prefixes_subset := fun _ _ => Finset.Subset.rfl
  domain_subset := fun _ => Set.Subset.rfl
  uses_subset := fun _ h => h

theorem PolySubAdditiveOf.add_left {A : PacketTuple C s} {p f g : PacketPolynomial s}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (h : PolySubAdditiveOf A p (.add f g) sign j α) :
    PolySubAdditiveOf A p f sign j α where
  children_subset := Set.subset_union_left.trans h.children_subset
  prefixes_subset := fun d β => Finset.subset_union_left.trans (h.prefixes_subset d β)
  domain_subset := fun ν => (h.domain_subset ν).trans Set.inter_subset_left
  uses_subset := fun e he => h.uses_subset e (Or.inl he)

theorem PolySubAdditiveOf.add_right {A : PacketTuple C s} {p f g : PacketPolynomial s}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (h : PolySubAdditiveOf A p (.add f g) sign j α) :
    PolySubAdditiveOf A p g sign j α where
  children_subset := Set.subset_union_right.trans h.children_subset
  prefixes_subset := fun d β => Finset.subset_union_right.trans (h.prefixes_subset d β)
  domain_subset := fun ν => (h.domain_subset ν).trans Set.inter_subset_right
  uses_subset := fun e he => h.uses_subset e (Or.inr he)

theorem PolySubAdditiveOf.parent_prefixes {A : PacketTuple C s} {p q : PacketPolynomial s}
    {D : PacketData C} {R : PacketRequest m n k b}
    {t : TransitionRequest m} (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels :=
  fun β hβ => polyBandScopedEval_source_prefixes A p D R t.sign t.band t.prefixValues
    (polyControlPlan_parent_requested A p D R t ht) β
    (hsub.prefixes_subset t.band.castSucc t.prefixValues hβ)

theorem PolySubAdditiveOf.child_prefixes {A : PacketTuple C s} {p q : PacketPolynomial s}
    {D : PacketData C} {R : PacketRequest m n k b}
    {t : TransitionRequest m} (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (h : t.band.val + 1 < m)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      (t.sign, ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working)).labels :=
  fun c hc β hβ => polyBandScopedEval_source_prefixes A p D R t.sign
    ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues c)
    (polyControlPlan_child_label A p D R t ht c
      (sourcePrefixTruncation_terms_subset hsub.children_subset hc))
    β (hsub.prefixes_subset (⟨t.band.val + 1, h⟩ : Fin m).castSucc (Fin.snoc t.prefixValues c) hβ)

theorem PolySubAdditiveOf.input_terminal_child_in_domain {A : PacketTuple C s}
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    {p : PacketPolynomial s} {D : PacketData C}
    {R Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    {t : TransitionRequest m} (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    {e : Fin s}
    (hsub : PolySubAdditiveOf A p (.input e) t.sign t.band t.prefixValues)
    {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base z) :
    z ∈ ((evalMap e).evaluateOverlay
      (((commonSourcePreparation { A with evaluationMap := evalMap }
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
      E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
  have hc_p : c ∈ ((polyControlPlan A p D R).truncation t ht).terms :=
    sourcePrefixTruncation_terms_subset hsub.children_subset hc
  have hβ : (PacketLabel.child t.band t.prefixValues c).2 ∈ polyRawSourcePrefixes A t.sign p
      (PacketLabel.child t.band t.prefixValues c).1
      (PacketLabel.child t.band t.prefixValues c).2 :=
    hsub.prefixes_subset (PacketLabel.child t.band t.prefixValues c).1
      (PacketLabel.child t.band t.prefixValues c).2
      (Finset.mem_singleton_self _)
  exact polyControlPlan_child_source_in_domain A evalMap p D R Q_base hMO E_base
    e t ht hc_p hβ hz reads

theorem PolySubAdditiveOf.input_terminal_ordinary_in_domain {A : PacketTuple C s}
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    {p : PacketPolynomial s} {D : PacketData C}
    {R Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    {t : TransitionRequest m} (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hlast : t.band.val + 1 = m) {e : Fin s}
    (hsub : PolySubAdditiveOf A p (.input e) t.sign t.band t.prefixValues)
    {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    T_base.ordinary.value z ∈
      ((A.core e).coefficient t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain := by
  have hc_p : c ∈ ((polyControlPlan A p D R).truncation t ht).terms :=
    sourcePrefixTruncation_terms_subset hsub.children_subset hc
  let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
  have hdom_p := polyControlPlan_terminal_child_ordinary_in_domain A evalMap p D R Q_base hMO
    t ht hlast hc_p hz
  exact hsub.domain_subset ν hdom_p

/-- Recursive norm bound for `polySubNonterminalTransitionRemainderJet` over
additive decompositions (`constant`, `input`, `add`, `mul`). -/
theorem polySubNonterminalTransitionRemainderJet_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base z)
    {B : ℝ}
    (h_in : ∀ e : Fin s, p.UsesInput e →
      ‖transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms
        word z‖ ≤ B)
    (h_mul : ∀ f g : PacketPolynomial s,
      (hsub : PolySubAdditiveOf A p (.mul f g) t.sign t.band t.prefixValues) →
      ‖polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
        (.mul f g)
        (sourcePrefixTruncation (polyRawFamily A (.mul f g)).tree t.sign t.band t.prefixValues t.budget).terms
        (hsub.parent_prefixes ht) (hsub.child_prefixes ht h) word z‖ ≤ B)
    (q : PacketPolynomial s)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ‖polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
      q
      (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band t.prefixValues t.budget).terms
      (hsub.parent_prefixes ht) (hsub.child_prefixes ht h) word z‖ ≤
      (polyAddTermCount q : ℝ) * B := by
  induction q with
  | constant c =>
    rw [polySubNonterminalTransitionRemainderJet_constant_eq_zero, norm_zero]
    simp [polyAddTermCount]
  | input e =>
    rw [polySubNonterminalTransitionRemainderJet_input_eq A evalMap p D R Q_base hMO E_base
      t h e (hsub.parent_prefixes ht) (hsub.child_prefixes ht h) word hz.1]
    simpa [polyAddTermCount] using h_in e (hsub.uses_subset e rfl)
  | add f g ih_f ih_g =>
    rw [polySubNonterminalTransitionRemainderJet_add_eq A evalMap p D R Q_base hMO E_base
      t h f g (hsub.parent_prefixes ht) (hsub.child_prefixes ht h) word
      (polyOperandBand_next A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base t h hz reads)]
    have hf := ih_f hsub.add_left
    have hg := ih_g hsub.add_right
    calc
      ‖polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
          f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
          (hsub.add_left.parent_prefixes ht) (hsub.add_left.child_prefixes ht h) word z +
        polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
          g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
          (hsub.add_right.parent_prefixes ht) (hsub.add_right.child_prefixes ht h) word z‖
        ≤ ‖polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
            f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
            (hsub.add_left.parent_prefixes ht) (hsub.add_left.child_prefixes ht h) word z‖ +
          ‖polySubNonterminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t h
            g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
            (hsub.add_right.parent_prefixes ht) (hsub.add_right.child_prefixes ht h) word z‖ :=
          norm_add_le _ _
      _ ≤ (polyAddTermCount f : ℝ) * B + (polyAddTermCount g : ℝ) * B := add_le_add hf hg
      _ = (polyAddTermCount (.add f g) : ℝ) * B := by
          simp only [polyAddTermCount, Nat.cast_add, add_mul]
  | mul f g =>
    simpa [polyAddTermCount] using h_mul f g hsub

/-- Recursive norm bound for `polySubTerminalTransitionRemainderJet` over
additive decompositions (`constant`, `input`, `add`, `mul`). -/
theorem polySubTerminalTransitionRemainderJet_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      (polyControlPlan A p D R).working).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ (polyControlPlan A p D R).working.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p (polyControlPlan A p D R).working Q_base hMO E_base z)
    {B : ℝ}
    (h_in : ∀ e : Fin s, p.UsesInput e →
      ‖transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p (polyControlPlan A p D R).working))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms
        word z‖ ≤ B)
    (h_mul : ∀ f g : PacketPolynomial s,
      (hsub : PolySubAdditiveOf A p (.mul f g) t.sign t.band t.prefixValues) →
      ‖polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
        (.mul f g)
        (sourcePrefixTruncation (polyRawFamily A (.mul f g)).tree t.sign t.band t.prefixValues t.budget).terms
        (hsub.parent_prefixes ht) word z‖ ≤ B)
    (q : PacketPolynomial s)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ‖polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
      q
      (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band t.prefixValues t.budget).terms
      (hsub.parent_prefixes ht) word z‖ ≤
      (polyAddTermCount q : ℝ) * B := by
  induction q with
  | constant c =>
    rw [polySubTerminalTransitionRemainderJet_constant_eq_zero, norm_zero]
    simp [polyAddTermCount]
  | input e =>
    rw [polySubTerminalTransitionRemainderJet_input_eq A evalMap p D R Q_base hMO E_base
      t hlast e (hsub.parent_prefixes ht) word hz.1
      (fun c hc => hsub.input_terminal_child_in_domain evalMap hMO E_base ht hc hz reads)
      (fun c hc => hsub.input_terminal_ordinary_in_domain evalMap hMO ht hlast hc hz.1)]
    simpa [polyAddTermCount] using h_in e (hsub.uses_subset e rfl)
  | add f g ih_f ih_g =>
    rw [polySubTerminalTransitionRemainderJet_add_eq A evalMap p D R Q_base hMO E_base
      t hlast f g (hsub.parent_prefixes ht) word
      (fun c hc => hsub.domain_subset
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)
        (polyControlPlan_terminal_child_ordinary_in_domain A evalMap p D R Q_base hMO
          t ht hlast (sourcePrefixTruncation_terms_subset hsub.children_subset hc) hz.1))]
    have hf := ih_f hsub.add_left
    have hg := ih_g hsub.add_right
    calc
      ‖polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
          f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
          (hsub.add_left.parent_prefixes ht) word z +
        polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
          g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
          (hsub.add_right.parent_prefixes ht) word z‖
        ≤ ‖polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
            f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
            (hsub.add_left.parent_prefixes ht) word z‖ +
          ‖polySubTerminalTransitionRemainderJet A evalMap p D R Q_base hMO E_base t hlast
            g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
            (hsub.add_right.parent_prefixes ht) word z‖ :=
          norm_add_le _ _
      _ ≤ (polyAddTermCount f : ℝ) * B + (polyAddTermCount g : ℝ) * B := add_le_add hf hg
      _ = (polyAddTermCount (.add f g) : ℝ) * B := by
          simp only [polyAddTermCount, Nat.cast_add, add_mul]
  | mul f g =>
    simpa [polyAddTermCount] using h_mul f g hsub

#print axioms polyOrdinaryScale_nonneg
#print axioms polyOrdinaryNormalization
#print axioms polyOrdinaryRequestedSourceDomain
#print axioms polyFormulaEvaluationOfBase
#print axioms polyBackgroundTransitionOfBase
#print axioms polyRawScopedEval_jet_logLe
#print axioms polyOutputSafeGrowthOfInput
#print axioms polyRawScopedEval_defect_zero
#print axioms polyOutputRawDefectZeroOfInput
#print axioms transitionWeightJet_evaluateWeaken_eq
#print axioms polyBandScopedEval_input_jet_eq
#print axioms polyBaseNonterminalTransitionRemainderJet_input_eq
#print axioms polySubBandScopedEval_mul_jet_eq
#print axioms liftedEvaluation_jet_zero_of_absent_raw
#print axioms polyTerminalCoefficient_zero_of_absent_child
#print axioms polySubNonterminalTransitionRemainderJet_add_same_terms
#print axioms polySubNonterminalTransitionRemainderJet_add_eq
#print axioms polySubNonterminalTransitionRemainderJet_input_eq
#print axioms polySubNonterminalTransitionRemainderJet_constant_eq_zero
#print axioms polySubTerminalTransitionRemainderJet_subset_eq
#print axioms polySubTerminalTransitionRemainderJet_constant_eq_zero
#print axioms polySubTerminalTransitionRemainderJet_add_same_terms
#print axioms polySubTerminalTransitionRemainderJet_add_eq
#print axioms polySubTerminalTransitionRemainderJet_input_eq
#print axioms polyControlPlan_terminal_child_ordinary_in_domain
#print axioms polyControlPlan_child_source_in_domain
#print axioms polyTerminalCoefficient_mul_jet_eq
#print axioms polyBaseTerminalTransitionRemainderJet_input_eq
#print axioms polyBaseTerminalTransitionRemainderJet_add_eq
#print axioms polyBaseNonterminalTransitionRemainderJet_add_eq
#print axioms polySubNonterminalTransitionRemainderJet_mul_expand
#print axioms polySubTerminalTransitionRemainderJet_mul_expand
#print axioms polyBaseNonterminalTransitionRemainderJet_mul_expand
#print axioms polyBaseTerminalTransitionRemainderJet_mul_expand
#print axioms reachableRawPrefix_snoc_iff
#print axioms rawPrefixProductFiber_snoc_iff
#print axioms polySubNonterminalTransitionRemainderJet_mul_norm_le
#print axioms polySubTerminalTransitionRemainderJet_mul_norm_le
#print axioms polySubNonterminalTransitionRemainderJet_norm_le
#print axioms polySubTerminalTransitionRemainderJet_norm_le
end Hilbert16.PacketCalculus
