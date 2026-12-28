import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedEvaluation
/-!
# Supported sources of the polynomial packet inherited from its base

The polynomial core keeps the backgrounds, background atlases and cutoffs of
the base packet, and its evaluation keeps their base evaluations. A supported
source of a base background defect is therefore a supported source of the
same polynomial background defect, with the same mechanism, value, cost and
precision, after strengthening the numerical threshold.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The prepared request of the polynomial map. -/
abbrev polyPrepReq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare R

theorem polyOverlay_refines_right (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (h : (polyPrepReq A evalMap p R).Refines Q) :
    (R.overlay Q).Refines Q :=
  PacketRequest.overlay_refines_right
    (((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).refines R).trans h)

/-- The polynomial evaluation of a base evaluation, on the overlay request. -/
abbrev polyEvalOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (h : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) :
    PacketEvaluation (polyOrdinaryTerminalCore A p)
      (T.weaken (polyOverlay_refines_right A evalMap p h)) :=
  (polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay h E

/-- Every normalization request of an overlay request is realized on its band
room by the lifted band-monomial formula evaluation. -/
def polyOutNormalization (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {Q : PacketRequest m n k b} (R : PacketRequest m n k b) (ι : Type)
    (A_t : ControlledPacketTests F b (R.overlay Q) ι)
    (E : ∀ i, PacketEvaluation (polyOrdinaryTerminalCore A p) (A_t.test i))
    (i : ι) (sign : Bool) (r : NormalizationRequest m)
    (_ : r ∈ (R.overlay Q).normalizations) :
    FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
      ((A_t.test i).geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    bandMonomialFormulaEvaluation (E i) sign r.band (fun l => -r.exponent l)

/-- The polynomial normalization has the jets of any base evaluation of the same
normalization formula.
Sketch: at `z` take the two local formulas (`FormulaEvaluation.local_formula`)
on open sets `W`, `W'` around `T.input z`. Both evaluate
`exp (∑ i, ν i * exp (log_i))` with logarithm representatives whose tags are the
same band lift (`logarithm_lift`), so the two atom valuations agree on
`W ∩ W'` by `LiftedFunction.overlap`. Hence the two formula values agree on a
neighbourhood of `T.input z`, and their independent jets at `T.input z` agree
(jets depend only on the germ). -/
theorem polyOutNormalization_jet_eq_base (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (sign : Bool) (r : NormalizationRequest m)
    (hr : r ∈ (R.overlay Q).normalizations)
    (N : FormulaEvaluation (E_base i) (PacketFormula.normalization sign r.band r.exponent)
      ((A_base.test i).geometry.room sign r.band).domain)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((A_base.test i).geometry.room sign r.band).domain) :
    (polyOutNormalization A evalMap p R ι
      (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
      i sign r hr).jet word z = N.jet word z := by
  let h_weaken := polyOverlay_refines_right A evalMap p h_src
  let A_disp := A_base.weaken h_weaken rfl
  let E_disp := fun i => polyEvalOfBase A evalMap p h_src (E_base i)
  let M := polyOutNormalization A evalMap p R ι A_disp E_disp i sign r hr
  have hzM : z ∈ ((A_disp.test i).geometry.room sign r.band).domain :=
    (A_base.test i).mem_weaken_domain_of_backstep h_weaken rfl hz
  obtain ⟨WM, vM, hWM_open, hxM, hM_atoms, -, hM_jet⟩ := M.local_formula z hzM
  obtain ⟨WN, vN, hWN_open, hxN, hN_atoms, -, hN_jet⟩ := N.local_formula z hz
  let x₀ := (A_base.test i).input z
  have h_open : IsOpen (WM ∩ WN) := hWM_open.inter hWN_open
  have hx₀ : x₀ ∈ WM ∩ WN := ⟨hxM, hxN⟩
  have heq : Set.EqOn
      ((PacketFormula.normalization sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization sign r.band r.exponent).eval vN)
      (WM ∩ WN) := by
    intro w hw
    have hval : ∀ l : Fin m, vM (.logarithm sign r.band l) w = vN (.logarithm sign r.band l) w := by
      intro l
      have haM : (PacketAtom.logarithm sign r.band l : PacketAtom (polyOrdinaryTerminalCore A p)) ∈
          (PacketFormula.normalization sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      have haN : (PacketAtom.logarithm sign r.band l : PacketAtom C) ∈
          (PacketFormula.normalization sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      obtain ⟨rM, htagM, hdomM, hvalM⟩ := hM_atoms _ haM
      obtain ⟨rN, htagN, hdomN, hvalN⟩ := hN_atoms _ haN
      have h1 : (C.logarithm sign r.band l).tag rM = (E_base i).lift sign r.band := by
        exact htagM.trans (((E_disp i).logarithm_lift sign r.band l).trans
          (congrFun (congrFun ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay_lift h_src (E_base i)) sign) r.band))
      have h2 : (C.logarithm sign r.band l).tag rN = (E_base i).lift sign r.band := by
        exact htagN.trans ((E_base i).logarithm_lift sign r.band l)
      have htag : (C.logarithm sign r.band l).tag rM = (C.logarithm sign r.band l).tag rN :=
        h1.trans h2.symm
      have hoverlap := (C.logarithm sign r.band l).overlap rM rN htag
      have hw_dom : w ∈ (C.logarithm sign r.band l).domain rM ∩ (C.logarithm sign r.band l).domain rN :=
        ⟨hdomM hw.1, hdomN hw.2⟩
      exact (hvalM hw.1).trans ((hoverlap hw_dom).trans (hvalN hw.2).symm)
    have hsum : (∑ l, (r.exponent l : ℂ) * Complex.exp (vM (.logarithm sign r.band l) w)) =
        (∑ l, (r.exponent l : ℂ) * Complex.exp (vN (.logarithm sign r.band l) w)) :=
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => congrArg (fun t : ℂ => (r.exponent l : ℂ) * Complex.exp t) (hval l))
    have hterm := congrArg Complex.exp hsum
    exact (normalization_eval sign r.band r.exponent vM w).trans (hterm.trans (normalization_eval sign r.band r.exponent vN w).symm)
  have hloc : Filter.EventuallyEq (nhds x₀)
      ((PacketFormula.normalization sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization sign r.band r.exponent).eval vN) := by
    filter_upwards [h_open.mem_nhds hx₀] with y hy
    exact heq hy
  have hjet_eq := (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hloc word).self_of_nhds
  rw [hM_jet word, hN_jet word]
  exact hjet_eq


/-- The same cutoff or join mechanism, read in the polynomial core. -/
def polyOutMechanism (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s) {j : Fin m} :
    SourceMechanism C j → SourceMechanism (polyOrdinaryTerminalCore A p) j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i h => .join i h

theorem polyOutMechanism_joinIndex (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s) {j : Fin m}
    (μ : SourceMechanism C j) :
    (polyOutMechanism A evalMap p μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem polyOutMechanism_region (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (sign : Bool) {j : Fin m}
    (μ : SourceMechanism C j) :
    (polyOutMechanism A evalMap p μ).region
        (polyEvalOfBase A evalMap p hRQ E) sign =
      μ.region E sign := by
  cases μ with
  | cutoff => rfl
  | join i _ =>
    change ((T.weaken (polyOverlay_refines_right A evalMap p hRQ)).geometry.room sign i).collar = (T.geometry.room sign i).collar
    rw [T.weaken_room_of_backstep (polyOverlay_refines_right A evalMap p hRQ) rfl]

theorem polyOutMechanism_baseline (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (sign : Bool) {j : Fin m} (μ : SourceMechanism C j) :
    (polyOutMechanism A evalMap p μ).baseline sign
        (T.weaken (polyOverlay_refines_right A evalMap p hRQ)) =
      μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i h => rfl

/-- A base source of the band, read as a polynomial source under any threshold
whose readiness implies the base readiness. -/
def polyOutSourceOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (s : PacketSource E sign j H) :
    PacketSource (polyEvalOfBase A evalMap p hRQ E) sign j H' where
  mechanism := polyOutMechanism A evalMap p s.mechanism
  value := s.value
  support := by
    rw [polyOutMechanism_region]
    exact s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => by
    rw [polyOutMechanism_baseline A evalMap p hRQ]
    exact s.cost_comparison z (T.weaken_domain_subset (polyOverlay_refines_right A evalMap p hRQ) hz) (hready _ hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z (T.weaken_domain_subset (polyOverlay_refines_right A evalMap p hRQ) hz) (hready _ hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z (T.weaken_domain_subset (polyOverlay_refines_right A evalMap p hRQ) hz) (hready _ hr)

/-- The base atom of a non-raw polynomial atom. -/
theorem polyOutToBaseAtom_evaluation_background (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect (((PacketAtom.background sign j l :
        PacketAtom (polyOrdinaryTerminalCore A p))).evaluation
          (polyEvalOfBase A evalMap p hRQ E)) word direction =
      liftedDefect ((PacketAtom.background sign j l : PacketAtom C).evaluation E)
        word direction := by
  cases direction <;> rfl

theorem polyOutToBaseAtom_evaluation_backgroundRaw (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (l : Fin m) (sign : Bool)
    (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect (((PacketAtom.backgroundRaw l sign α :
        PacketAtom (polyOrdinaryTerminalCore A p))).evaluation
          (polyEvalOfBase A evalMap p hRQ E)) word direction =
      liftedDefect ((PacketAtom.backgroundRaw l sign α : PacketAtom C).evaluation E)
        word direction := by
  cases direction <;> rfl

/-- A base decomposition of a background or background-raw defect is a
polynomial decomposition of the same defect, term by term. -/
def polyOutDecompositionOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {a : PacketAtom (polyOrdinaryTerminalCore A p)} {a₀ : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (hdomain : a₀.domain E ⊆ a.domain (polyEvalOfBase A evalMap p hRQ E))
    (huse : ∀ z, (T.weaken (polyOverlay_refines_right A evalMap p hRQ)).SourceDemandAt a z →
      T.SourceDemandAt a₀ z)
    (hdefect : liftedDefect (a.evaluation (polyEvalOfBase A evalMap p
      hRQ E)) word direction = liftedDefect (a₀.evaluation E) word direction)
    (S : SourceDecomposition E sign j a₀ word direction H) :
    SourceDecomposition (polyEvalOfBase A evalMap p hRQ E)
      sign j a word direction H' where
  count := S.count
  source := fun q => polyOutSourceOfBase A evalMap p hRQ E hready (S.source q)
  atom_domain := fun z hz => hdomain (S.atom_domain
    ⟨⟨T.ownerRegion_weaken_subset (polyOverlay_refines_right A evalMap p hRQ) sign j .band hz.1.1,
      hz.1.2.1, hready _ hz.1.2.2⟩, huse z hz.2⟩)
  exact_sum := fun z hz => by
    rw [hdefect]
    exact S.exact_sum z ⟨⟨T.ownerRegion_weaken_subset (polyOverlay_refines_right A evalMap p hRQ) sign j .band hz.1.1,
      hz.1.2.1, hready _ hz.1.2.2⟩, huse z hz.2⟩
  root_count := S.root_count

theorem polyOutDecompositionOfBase_count (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {a : PacketAtom (polyOrdinaryTerminalCore A p)} {a₀ : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (hdomain : a₀.domain E ⊆ a.domain (polyEvalOfBase A evalMap p hRQ E))
    (huse : ∀ z, (T.weaken (polyOverlay_refines_right A evalMap p hRQ)).SourceDemandAt a z →
      T.SourceDemandAt a₀ z)
    (hdefect : liftedDefect (a.evaluation (polyEvalOfBase A evalMap p
      hRQ E)) word direction = liftedDefect (a₀.evaluation E) word direction)
    (S : SourceDecomposition E sign j a₀ word direction H) :
    (polyOutDecompositionOfBase A evalMap p hRQ E hready hdomain huse hdefect S).count =
      S.count := rfl

#print axioms polyOutSourceOfBase
#print axioms polyOutDecompositionOfBase

/-- A requested non-raw polynomial atom is the same requested base atom. -/
theorem polyOutRequested_background (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} {sign : Bool} {j : Fin m} {s : Bool} {j' l : Fin m}
    (ha : RequestedSourceObject (R.overlay Q) sign j
      (PacketAtom.background s j' l : PacketAtom (polyOrdinaryTerminalCore A p))) :
    RequestedSourceObject Q sign j (PacketAtom.background s j' l : PacketAtom C) := by
  rcases ha with ⟨_, h, _⟩ | ⟨l', h⟩ | ⟨_, _, h, _⟩
  · cases h
  · cases h
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases h

theorem polyOutRequested_backgroundRaw (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hRQ : (polyPrepReq A evalMap p R).Refines Q)
    {sign : Bool} {j : Fin m} {l : Fin m} {s : Bool} {α : PacketLabel m}
    (ha : RequestedSourceObject (R.overlay Q) sign j
      (PacketAtom.backgroundRaw l s α : PacketAtom (polyOrdinaryTerminalCore A p))) :
    RequestedSourceObject Q sign j (PacketAtom.backgroundRaw l s α : PacketAtom C) := by
  have hWQ := polyOverlay_refines_right A evalMap p hRQ
  rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨l', α', h, ⟨u, hu, hs, hb, hlab⟩⟩
  · cases h
  · cases h
  · cases h
    exact Or.inr (Or.inr ⟨_, _, rfl, ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hlab⟩⟩)

theorem polyOutRequested_not_logarithm (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {W : PacketRequest m n k b} {sign : Bool} {j : Fin m} {s : Bool} {j' l : Fin m}
    (ha : RequestedSourceObject W sign j
      (PacketAtom.logarithm s j' l : PacketAtom (polyOrdinaryTerminalCore A p))) :
    False := by
  rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> cases h

theorem polyOutRequested_not_cutoff (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {W : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {c : (polyOrdinaryTerminalCore A p).Cutoff}
    (ha : RequestedSourceObject W sign j
      (PacketAtom.cutoff c : PacketAtom (polyOrdinaryTerminalCore A p))) :
    False := by
  rcases ha with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> cases h

section Output

variable (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
  {R Q : PacketRequest m n k b}
  (h_src : (polyPrepReq A evalMap p R).Refines Q)
  {ι : Type} (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))

/-- Numerical losses of one fixed polynomial source term, on its original
active set and an additional loss cut. Cost largeness includes join sources;
the join weight and precision reserve are fixed before the loss level.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
structure PolyTermLossesOn (i : ι) {sign : Bool} {j : Fin m} {H : RateThreshold m}
    {G : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (href : W.Refines Q) (atom : PacketAtom G)
    (s : PacketSource (polyEvalOfBase A evalMap p h_src (E_base i))
      sign j H)
    (epsilon lossConstant joinWeight joinReserve : ℝ) (cut : RateThreshold m) : Prop where
  cost_large : ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom → cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → 1 ≤ epsilon * s.cost z
  raw_loss : s.mechanism.joinIndex = none → ∀ sign' α',
    ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
    (A_base.test i).MainLossDemandAt (R.overlay Q) sign' α' z →
    z ∈ (polyEvalOfBase A evalMap p h_src (E_base i)).lossDomain sign' α' →
      logPlusNorm (((polyEvalOfBase A evalMap p h_src (E_base i)).raw
        sign' α').jet word z) ≤ epsilon * s.cost z + lossConstant
  background_raw_loss : s.mechanism.joinIndex = none → ∀ sign' (j' : Fin m) (α' : Space j'.val) l,
    RequestedBackgroundLabel (R.overlay Q) sign' j' α' l →
    ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
    (A_base.test i).BackgroundDemandAt (R.overlay Q)
      l sign' ⟨j'.castSucc, α'⟩ z →
    z ∈ (E_base i).backgroundRawDomain l sign' ⟨j'.castSucc, α'⟩ →
      logPlusNorm (((E_base i).backgroundRaw l sign' ⟨j'.castSucc, α'⟩).jet word z) ≤
        epsilon * s.cost z + lossConstant
  background_loss : s.mechanism.joinIndex = none → ∀ l word,
    word ∈ (R.overlay Q).derivatives → ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      logPlusNorm (((E_base i).background sign j l).jet word z) ≤ epsilon * s.cost z + lossConstant
  rule_loss : ∀ c r hr hd hl cos hc,
    s.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
    ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      logPlusNorm (((E_base i).cutoff c).jet word z) ≤ epsilon * s.cost z + lossConstant
  normalization_loss : s.mechanism.joinIndex = none → ∀ r
    (hr : r ∈ (R.overlay Q).normalizations), r.band = j →
    ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      logPlusNorm ((polyOutNormalization A evalMap p R ι
        (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
        (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
        i sign r hr).jet word z) ≤ epsilon * s.cost z + lossConstant
  join_room : ∀ j', s.mechanism.joinIndex = some j' →
    joinWeight * (A_base.test i).geometry.constant * (A_base.test i).geometry.epsilon j' ≤
      joinReserve * (s.precision * s.costLower)
  join_normalization_loss : ∀ j', s.mechanism.joinIndex = some j' → ∀ r
    (hr : r ∈ (R.overlay Q).normalizations), r.band = j' →
    ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → z ∈ ((A_base.test i).geometry.room sign j').collar →
      logPlusNorm ((polyOutNormalization A evalMap p R ι
        (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
        (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
        i sign r hr).jet word z) ≤
        joinWeight * (((A_base.test i).geometry.determination sign j').scale j' z).re +
          epsilon * (A_base.test i).path.joinCost j' z.re + lossConstant
  later_join_normalization_loss : ∀ j', s.mechanism.joinIndex = some j' → ∀ r
    (hr : r ∈ (R.overlay Q).normalizations), j' < r.band →
    ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → z ∈ ((A_base.test i).geometry.room sign r.band).domain →
      logPlusNorm ((polyOutNormalization A evalMap p R ι
        (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
        (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
        i sign r hr).jet word z) ≤
        epsilon * (A_base.test i).path.joinCost j' z.re + lossConstant
  scale_loss : s.mechanism.joinIndex = none → ∀ sign' (j' l : Fin m), j' ≤ l → ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 → z ∈ ((A_base.test i).geometry.room sign' j').domain →
      |(((A_base.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((A_base.test i).geometry.determination sign' j').scale l z) ≤
        epsilon * s.cost z + lossConstant
  join_factor_loss : ∀ j', s.mechanism.joinIndex = some j' → ∀ z,
    z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom →
    cut.Ready (A_base.test i).path z.re →
    s.value z ≠ 0 →
      JoinFactorsBoundedAt
        (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
        (fun i => polyEvalOfBase A evalMap p h_src (E_base i)) i j' z
        (epsilon * (A_base.test i).path.joinCost j' z.re + lossConstant)

/-- The output certificate uses the polynomial atom on the overlay
request at the same point. Source: 03-separation.tex:174–205 and
04-calculus.tex:101–127,245–313,407–452. -/
abbrev PolyTermLosses (i : ι) {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (atom : PacketAtom (polyOrdinaryTerminalCore A p))
    (src : PacketSource (polyEvalOfBase A evalMap p h_src (E_base i)) sign j H)
    (epsilon lossConstant joinWeight joinReserve : ℝ) (cut : RateThreshold m) : Prop :=
  PolyTermLossesOn A evalMap p h_src A_base E_base i (polyOverlay_refines_right A evalMap p h_src)
    atom src epsilon lossConstant joinWeight joinReserve cut

/-- The source decompositions of the polynomial bounds: base decompositions for
background and background-raw atoms, and the given raw decompositions.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,407–452. -/
def polyOutOutputSources (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_raw : RateThreshold m)
    (rawSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
      RequestedSourceObject (R.overlay Q) sign j
        (PacketAtom.raw s α : PacketAtom (polyOrdinaryTerminalCore A p)) →
      ∀ word ∈ (R.overlay Q).derivatives,
      ∀ direction : DefectDirection (n + k),
      SourceDecomposition (polyEvalOfBase A evalMap p h_src (E_base i))
        sign j (PacketAtom.raw s α) word direction H_raw)
    (T_out : RateThreshold m)
    (hready_base : ∀ i u, T_out.Ready (A_base.test i).path u →
      B_base.threshold.Ready (A_base.test i).path u)
    (hready_raw : ∀ i u, T_out.Ready (A_base.test i).path u → H_raw.Ready (A_base.test i).path u)
    (i : ι) (sign : Bool) (j : Fin m) :
    ∀ (a : PacketAtom (polyOrdinaryTerminalCore A p)),
      RequestedSourceObject (R.overlay Q) sign j a →
      ∀ word ∈ (R.overlay Q).derivatives,
      ∀ direction : DefectDirection (n + k),
      SourceDecomposition (polyEvalOfBase A evalMap p h_src (E_base i))
        sign j a word direction T_out
  | .raw s α, ha, word, hw, direction =>
      strengthenDecomposition (hready_raw i) (rawSources i sign j s α ha word hw direction)
  | .background s j' l, ha, word, hw, direction =>
      polyOutDecompositionOfBase A evalMap p h_src (E_base i)
        (a₀ := (.background s j' l)) (hready_base i)
        (fun z hz => (A_base.test i).mem_weaken_domain (polyOverlay_refines_right A evalMap p h_src)
          hz ((A_base.test i).cut_lt_re_of_mem_room hz))
        (fun _ _ => trivial)
        (polyOutToBaseAtom_evaluation_background A evalMap p h_src (E_base i)
          s j' l word direction)
        (B_base.sources i sign j (.background s j' l)
          (polyOutRequested_background A evalMap p ha) word
          ((polyOverlay_refines_right A evalMap p h_src).2.2.1 hw)
          direction)
  | .backgroundRaw l s α, ha, word, hw, direction =>
      polyOutDecompositionOfBase A evalMap p h_src (E_base i)
        (a₀ := (.backgroundRaw l s α)) (hready_base i) Set.Subset.rfl
        (by
          intro z demand
          obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := demand
          exact ⟨v, (polyOverlay_refines_right A evalMap p h_src).2.2.2.1 v hv,
            hs, hb, he, ho, (A_base.test i).ownerRegion_weaken_subset
              (polyOverlay_refines_right A evalMap p h_src) _ _ _ hz⟩)
        (polyOutToBaseAtom_evaluation_backgroundRaw A evalMap p h_src (E_base i)
          l s α word direction)
        (B_base.sources i sign j (.backgroundRaw l s α)
          (polyOutRequested_backgroundRaw A evalMap p h_src ha) word
          ((polyOverlay_refines_right A evalMap p h_src).2.2.1 hw)
          direction)
  | .logarithm _ _ _, ha, _, _, _ =>
      (polyOutRequested_not_logarithm A evalMap p ha).elim
  | .cutoff _, ha, _, _, _ =>
      (polyOutRequested_not_cutoff A evalMap p ha).elim

end Output

#print axioms polyOutOutputSources

section OutputLosses

variable (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
  {R Q : PacketRequest m n k b}
  (h_src : (polyPrepReq A evalMap p R).Refines Q)
  {ι : Type} (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))

/-- Loss conditions survive a stronger threshold. -/
theorem PolyTermLosses.strengthen {i : ι} {sign : Bool} {j : Fin m}
    {atom : PacketAtom (polyOrdinaryTerminalCore A p)}
    {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready (A_base.test i).path u → H.Ready (A_base.test i).path u)
    {s : PacketSource (polyEvalOfBase A evalMap p h_src (E_base i))
      sign j H} {epsilon lossConstant joinWeight joinReserve : ℝ} {cut : RateThreshold m}
    (L : PolyTermLosses A evalMap p h_src A_base E_base i atom s epsilon lossConstant
      joinWeight joinReserve cut) :
    PolyTermLosses A evalMap p h_src A_base E_base i atom
      (strengthenSource (H := H) (H' := H') hready s) epsilon lossConstant joinWeight joinReserve cut where
  cost_large := fun z hz hcut hv => L.cost_large z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  raw_loss := fun hn sign' α' word hw z hz hcut hv hd hzD =>
    L.raw_loss hn sign' α' word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd hzD
  background_raw_loss := fun hn sign' j' α' l hreq word hw z hz hcut hv hd hzD =>
    L.background_raw_loss hn sign' j' α' l hreq word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd hzD
  background_loss := fun hn l word hw z hz hcut hv =>
    L.background_loss hn l word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  rule_loss := fun c r hr' hd hl cos hc hm word hw z hz hcut hv =>
    L.rule_loss c r hr' hd hl cos hc hm word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  normalization_loss := fun hn r hr' hb word hw z hz hcut hv =>
    L.normalization_loss hn r hr' hb word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv
  join_room := L.join_room
  join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hc =>
    L.join_normalization_loss j' hj r hr' hb word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hc
  later_join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hd =>
    L.later_join_normalization_loss j' hj r hr' hb word hw z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd
  scale_loss := fun hn sign' j' l hjl z hz hcut hv hd =>
    L.scale_loss hn sign' j' l hjl z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv hd
  join_factor_loss := fun j' hj z hz hcut hv => L.join_factor_loss j' hj z ⟨⟨hz.1.1, hz.1.2.1, hready _ hz.1.2.2⟩, hz.2⟩ hcut hv

theorem polyOutMechanism_eq_cutoff {j : Fin m} {μ : SourceMechanism C j}
    {c : C.Cutoff} {r : Fin m} {hr : r < j} {hd : r ∉ Set.range F.freeNode}
    {hl : ∀ l, l < j → F.coefficient r l = 0} {cos : Option (Fin m)}
    {hc : ∀ l, cos = some l → j ≤ l}
    (h : polyOutMechanism A evalMap p μ =
      (SourceMechanism.cutoff c r hr hd hl cos hc :
        SourceMechanism (polyOrdinaryTerminalCore A p) j)) :
    μ = SourceMechanism.cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' =>
    simp only [polyOutMechanism] at h
    cases h
    rfl
  | join i hi => cases h

/-- A base source term keeps all its loss conditions in the polynomial bounds,
once the polynomial raws have logarithmic size `o(U)` on its active set.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
theorem polyOutTermLosses_ofBase (B_base : DifferentiatedPacketBounds A_base E_base)
    {eta c epsilon lossConstant : ℝ} {cut : RateThreshold m}
    (hbase : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    (hloss : eta ≤ epsilon) (hconst : c ≤ lossConstant)
    (joinReserve : ℝ) (hreserve : B_base.joinReserve ≤ joinReserve)
    (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
    {G : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (href : W.Refines Q) (atom : PacketAtom G)
    (used : ∀ z, ((A_base.test s_b.member).weaken href).SourceDemandAt atom z →
        (A_base.test s_b.member).SourceDemandAt s_b.atom z)
    (hraw : s_b.term.mechanism.joinIndex = none → ∀ sign' α',
      ∀ word ∈ (R.overlay Q).derivatives, ∀ z ∈ s_b.active,
      cut.Ready (A_base.test s_b.member).path z.re →
      (A_base.test s_b.member).MainLossDemandAt
        (R.overlay Q) sign' α' z →
      z ∈ (polyEvalOfBase A evalMap p h_src (E_base s_b.member)).lossDomain
        sign' α' →
      logPlusNorm (((polyEvalOfBase A evalMap p h_src
        (E_base s_b.member)).raw sign' α').jet word z) ≤
          epsilon * s_b.term.cost z + lossConstant)
    (hjoinraw : ∀ j', s_b.term.mechanism.joinIndex = some j' → ∀ z ∈ s_b.active,
      cut.Ready (A_base.test s_b.member).path z.re →
      JoinFactorsBoundedAt
        (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
        (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
        s_b.member j' z (epsilon * (A_base.test s_b.member).path.joinCost j' z.re + lossConstant))
    {H' : RateThreshold m}
    (hready : ∀ u, H'.Ready (A_base.test s_b.member).path u →
      B_base.threshold.Ready (A_base.test s_b.member).path u) :
    PolyTermLossesOn A evalMap p h_src A_base E_base s_b.member href atom
      (polyOutSourceOfBase A evalMap p h_src (E_base s_b.member) hready s_b.term)
      epsilon lossConstant B_base.joinWeight joinReserve cut := by
  have hWQ := polyOverlay_refines_right A evalMap p h_src
  have hb : W.backstep ≤ Q.backstep := href.2.2.2.2.2.2.2.2.2.2.1
  have hact : ∀ z, z ∈ ((A_base.test s_b.member).weaken href).sourceRegion
      H' s_b.sign s_b.band atom → s_b.term.value z ≠ 0 → z ∈ s_b.active :=
    fun z hz hv => ⟨⟨⟨(A_base.test s_b.member).ownerRegion_weaken_subset href _ _ .band hz.1.1,
      (sub_le_sub_left hb _).trans hz.1.2.1, hready _ hz.1.2.2⟩, used z hz.2⟩, hv⟩
  have hcost : ∀ z, z ∈ ((A_base.test s_b.member).weaken href).sourceRegion
      H' s_b.sign s_b.band atom → s_b.term.value z ≠ 0 →
      0 ≤ s_b.term.cost z :=
    fun z hz hv => (s_b.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active (hact z hz hv)) (hready _ hz.1.2.2) hv).le
  have hmono : ∀ z, z ∈ ((A_base.test s_b.member).weaken href).sourceRegion
      H' s_b.sign s_b.band atom → s_b.term.value z ≠ 0 →
      eta * s_b.term.cost z + c ≤
        epsilon * s_b.term.cost z + lossConstant :=
    fun z hz hv => add_le_add (mul_le_mul_of_nonneg_right hloss (hcost z hz hv)) hconst
  have hjoin : ∀ j', (polyOutSourceOfBase A evalMap p h_src (E_base s_b.member)
      hready s_b.term).mechanism.joinIndex = some j' → s_b.term.mechanism.joinIndex = some j' :=
    fun j' h => (polyOutMechanism_joinIndex A evalMap p _).symm.trans h
  have hnone : (polyOutSourceOfBase A evalMap p h_src (E_base s_b.member)
      hready s_b.term).mechanism.joinIndex = none → s_b.term.mechanism.joinIndex = none :=
    fun h => (polyOutMechanism_joinIndex A evalMap p _).symm.trans h
  refine
    { cost_large := fun z hz hcut hv =>
        (hbase.cost_large s_b z (hact z hz hv) hcut).trans
          (mul_le_mul_of_nonneg_right hloss (hcost z hz hv))
      raw_loss := fun hn sign' α' word hw z hz hcut hv demand hzD =>
        hraw (hnone hn) sign' α' word hw z (hact z hz hv) hcut demand hzD
      background_raw_loss := fun hn sign' j' α' l hreq word hw z hz hcut hv demand hzD => ?_
      background_loss := fun hn l word hw z hz hcut hv =>
        (hbase.cutoff_background_loss s_b (hnone hn) l word (hWQ.2.2.1 hw) z
          (hact z hz hv) hcut).trans (hmono z hz hv)
      rule_loss := fun c r hr' hd hl cos hc hm word hw z hz hcut hv =>
        (hbase.cutoff_rule_loss s_b c r hr' hd hl cos hc
          (polyOutMechanism_eq_cutoff A evalMap p hm) word (hWQ.2.2.1 hw) z
          (hact z hz hv) hcut).trans (hmono z hz hv)
      normalization_loss := fun hn r hr' hb word hw z hz hcut hv => ?_
      join_room := fun j' hj => (B_base.join_precision_room s_b j' (hjoin j' hj)).trans
        (mul_le_mul_of_nonneg_right hreserve
          (mul_pos s_b.term.precision_positive s_b.term.costLower_positive).le)
      join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hc => ?_
      later_join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hd => ?_
      scale_loss := fun hn sign' j' l hjl z hz hcut hv hd =>
        (hbase.cutoff_scale_loss s_b (hnone hn) sign' j' l hjl z (hact z hz hv) hcut hd).trans
          (hmono z hz hv)
      join_factor_loss := fun j' hj z hz hcut hv => hjoinraw j' (hjoin j' hj) z (hact z hz hv) hcut }
  · obtain ⟨u, hu, hs, hbn, hlab⟩ := hreq
    exact (hbase.cutoff_background_raw_loss s_b (hnone hn) sign' j' α' l
      ⟨u, hWQ.2.2.2.1 u hu, hs, hbn, hlab⟩ word (hWQ.2.2.1 hw) z (hact z hz hv) hcut
      (by
        obtain ⟨v, hv', hs', hb', he', ho', hz'⟩ := demand
        exact ⟨v, hWQ.2.2.2.1 v hv', hs', hb', he', ho', hz'⟩) hzD).trans
      (hmono z hz hv)
  · have hzr : z ∈ ((A_base.test s_b.member).geometry.room s_b.sign r.band).domain :=
      hb ▸ PacketSourceIndex.mem_room_of_mem_active (hact z hz hv)
    rw [polyOutNormalization_jet_eq_base A evalMap p h_src A_base E_base
      s_b.member s_b.sign r hr' (B_base.normalization s_b.member s_b.sign r hr') word hzr]
    exact (hbase.cutoff_normalization_loss s_b (hnone hn) r hr' hb word (hWQ.2.2.1 hw) z
      (hact z hz hv) hcut).trans (hmono z hz hv)
  · have hzr : z ∈ ((A_base.test s_b.member).geometry.room s_b.sign r.band).domain :=
      hb ▸ hc.1
    rw [polyOutNormalization_jet_eq_base A evalMap p h_src A_base E_base
      s_b.member s_b.sign r hr' (B_base.normalization s_b.member s_b.sign r hr') word hzr]
    refine (hbase.join_normalization_loss s_b j' (hjoin j' hj) r hr' hb word (hWQ.2.2.1 hw) z
      (hact z hz hv) hcut hc).trans ?_
    have := mul_le_mul_of_nonneg_right hloss
      (joinCost_pos_of_room (A_base.test s_b.member) s_b.sign s_b.band j'
        (PacketSourceIndex.mem_room_of_mem_active (hact z hz hv))).le
    linarith
  · rw [polyOutNormalization_jet_eq_base A evalMap p h_src A_base E_base
      s_b.member s_b.sign r hr' (B_base.normalization s_b.member s_b.sign r hr') word hd]
    refine (hbase.later_join_normalization_loss s_b j' (hjoin j' hj) r hr' hb word
      (hWQ.2.2.1 hw) z (hact z hz hv) hcut hd).trans ?_
    have := mul_le_mul_of_nonneg_right hloss
      (joinCost_pos_of_room (A_base.test s_b.member) s_b.sign s_b.band j'
        (PacketSourceIndex.mem_room_of_mem_active (hact z hz hv))).le
    linarith

end OutputLosses

section RawLoss

variable (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
  {R Q : PacketRequest m n k b}
  (h_src : (polyPrepReq A evalMap p R).Refines Q)
  {ι : Type} (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))
  (B_base : DifferentiatedPacketBounds A_base E_base)

/-- One fixed affine coefficient pair controls the polynomial raws and
the original numerical bound at every loss-controlled point, for all
nonnegative numerical levels and constants. A polynomial raw is a polynomial
in the input raws controlled by the input transports.
Source: 04-calculus.tex:305–310,407–415. -/
structure PolyRawLoss (kappa offset : ℝ) : Prop where
  base_le : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ),
    z ∈ ((A_base.test i).geometry.room sign j).domain →
    B_base.LossControlledAt eta c i sign j z cost →
    eta * cost + c ≤ kappa * (eta * cost + c) + offset
  raw_loss : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ),
    z ∈ ((A_base.test i).geometry.room sign j).domain →
    B_base.LossControlledAt eta c i sign j z cost → ∀ sign' α',
    (A_base.test i).MainLossDemandAt (R.overlay Q) sign' α' z →
    ∀ word ∈ (R.overlay Q).derivatives,
    z ∈ (polyEvalOfBase A evalMap p h_src (E_base i)).lossDomain sign' α' →
    logPlusNorm (((polyEvalOfBase A evalMap p h_src (E_base i)).raw sign' α').jet word z) ≤
      kappa * (eta * cost + c) + offset

/-- The same fixed affine coefficient pair transports the later-band
factors of the base at every nonnegative numerical level and constant. A
polynomial band raw jet is a finite Leibniz sum of products of input raw jets of
the same band, the input transports keep the later-band join control
(`PreparedBoundsOutput.loss_transport`), and the background raws, backgrounds and
scales are the base ones (03-separation.tex:197–202; 04-calculus.tex:305–310,
425–429). -/
structure PolyRawJoinLoss (B_base : DifferentiatedPacketBounds A_base E_base)
    (kappa offset : ℝ) : Prop where
  join_loss : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ (i : ι) (j : Fin m) (z : ℂ),
    JoinFactorsBoundedAt A_base E_base i j z
      (eta * (A_base.test i).path.joinCost j z.re + c) →
    JoinFactorsBoundedAt (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i)) i j z
      ((kappa * eta) * (A_base.test i).path.joinCost j z.re + (kappa * c + offset))

variable {A evalMap p h_src A_base E_base B_base}

/-- At an own cutoff source of the base, the polynomial raws have logarithmic
size at most the scaled numerical level times the cost plus the
scaled additive constant. -/
theorem PolyRawLoss.at_source {κ κ' : ℝ}
    (h : PolyRawLoss A evalMap p h_src A_base E_base B_base κ κ')
    {eta c : ℝ} (heta : 0 ≤ eta) (hc : 0 ≤ c) {cut : RateThreshold m}
    (hbase : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
    (hn : s_b.term.mechanism.joinIndex = none) :
    ∀ sign' α',
      ∀ word ∈ (R.overlay Q).derivatives, ∀ z ∈ s_b.active,
      cut.Ready (A_base.test s_b.member).path z.re →
      (A_base.test s_b.member).MainLossDemandAt
        (R.overlay Q) sign' α' z →
      z ∈ (polyEvalOfBase A evalMap p h_src (E_base s_b.member)).lossDomain
        sign' α' →
      logPlusNorm (((polyEvalOfBase A evalMap p h_src
        (E_base s_b.member)).raw sign' α').jet word z) ≤
        (κ * eta) * s_b.term.cost z +
          (κ * c + κ') := by
  intro sign' α' word hw z hz hcut hl hzD
  have hb := h.raw_loss eta c heta hc s_b.member s_b.sign s_b.band z (s_b.term.cost z) (PacketSourceIndex.mem_room_of_mem_active hz)
    (B_base.lossControlledAt_of_source hbase s_b hn hz hcut) sign' α' hl word hw hzD
  have he : κ * (eta * s_b.term.cost z + c) + κ' =
      κ * eta * s_b.term.cost z + (κ * c + κ') := by ring
  linarith

end RawLoss

#print axioms polyOutTermLosses_ofBase

end Hilbert16.PacketCalculus
