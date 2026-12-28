import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Sources
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Inherited source decompositions on the polynomial frame

Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,305–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Read a context atom on the polynomial core, using the context cutoff injection. -/
def frameContextAtom (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketAtom C → PacketAtom (framePolyCore A p)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff (Sum.inl c)

/-- A requested embedded context atom is requested on every larger context request. -/
theorem frameContextAtom_requested (A : PacketTuple C s) (p : PacketPolynomial s)
    {R X : PacketRequest m n k b} (hRX : R.Refines X) (sign : Bool) (j : Fin m)
    (a : PacketAtom C) (ha : RequestedSourceObject R sign j (frameContextAtom A p a)) :
    RequestedSourceObject X sign j a := by
  rcases ha with ⟨α, ha, hα⟩ | ⟨l, ha⟩ | ⟨l, α, ha, u, hu, hs, hb, hl⟩
  · cases a <;> simp only [frameContextAtom] at ha <;> cases ha
    refine Or.inl ⟨α,rfl,?_⟩
    rcases hα with label | ⟨v,hv,rest⟩
    · exact Or.inl (hRX.1 label)
    · exact Or.inr ⟨v,hRX.2.2.2.1 v hv,rest⟩
  · cases a <;> simp only [frameContextAtom] at ha <;> cases ha
    exact Or.inr (Or.inl ⟨l, rfl⟩)
  · cases a <;> simp only [frameContextAtom] at ha <;> cases ha
    exact Or.inr (Or.inr ⟨l, α, rfl, u, hRX.2.2.2.1 u hu, hs, hb, hl⟩)

/-- An inherited term retains its original context index and every numerical source datum.
See 03-separation.tex:174–205 and 04-calculus.tex:291–313,407–452. -/
structure FrameInheritedSourceTerm (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ectx : ∀ i, PacketEvaluation C (Tin.test i)}
    (Bctx : DifferentiatedPacketBounds Tin Ectx)
    (Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i))
    (i : ι) (sign : Bool) (j : Fin m) (H : RateThreshold m) where
  term : PacketSource (Eout i) sign j H
  origin : PacketSourceIndex Bctx.toUniformPacketBounds
  member_eq : origin.member = i
  sign_eq : origin.sign = sign
  band_eq : origin.band = j
  mechanism_eq : HEq term.mechanism
    (frameMechanismMap (D := framePolyCore A p) Sum.inl origin.term.mechanism)
  joinIndex_eq : term.mechanism.joinIndex = origin.term.mechanism.joinIndex
  /-- The inherited value is the original one on its own source region,
  and vanishes elsewhere. The cost and precision are unchanged.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,407–452. -/
  value_eq : term.value =
    ((Tin.test origin.member).sourceRegion Bctx.threshold origin.sign origin.band origin.atom).indicator
      origin.term.value
  cost_eq : term.cost = origin.term.cost
  costLower_eq : term.costLower = origin.term.costLower
  precision_eq : term.precision = origin.term.precision
  prefactor_eq : term.prefactor = origin.term.prefactor
  active_origin : ∀ z ∈ ((Tout.test i).geometry.room sign j).domain,
    H.Ready (Tout.test i).path z.re → term.value z ≠ 0 → z ∈ origin.active

/-- All requested non-raw context atoms retain their finite source bounds and term origins. -/
structure FrameInheritedSourceContract (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ectx : ∀ i, PacketEvaluation C (Tin.test i)}
    (Bctx : DifferentiatedPacketBounds Tin Ectx)
    (Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i))
    (H : RateThreshold m) where
  sources : ∀ i sign (j : Fin m) (a : PacketAtom C),
    RequestedSourceObject Rout sign j (frameContextAtom A p a) →
    (∀ sign α, a ≠ .raw sign α) → ∀ word ∈ Rout.derivatives, ∀ direction,
      SourceDecomposition (Eout i) sign j (frameContextAtom A p a) word direction H
  inherited : ∀ i sign j a ha hn word hw direction,
    Fin (sources i sign j a ha hn word hw direction).count →
      FrameInheritedSourceTerm A p Bctx Eout i sign j H
  inherited_term : ∀ i sign j a ha hn word hw direction q,
    (inherited i sign j a ha hn word hw direction q).term =
      (sources i sign j a ha hn word hw direction).source q
  source_count : ∀ i sign j a ha hn word hw direction,
    (sources i sign j a ha hn word hw direction).count ≤ Bctx.sourceCount
  source_precision : ∀ i sign j a ha hn word hw direction q,
    Bctx.sourcePrecision ≤ ((sources i sign j a ha hn word hw direction).source q).precision
  source_prefactor : ∀ i sign j a ha hn word hw direction q,
    ((sources i sign j a ha hn word hw direction).source q).prefactor ≤ Bctx.constant
  source_cost_lower : ∀ i sign j a ha hn word hw direction q,
    Bctx.sourcePrecision ≤ ((sources i sign j a ha hn word hw direction).source q).costLower

/-- Restrict the values of a supported source without changing the
mechanism, cost or constants.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
private def restrictInheritedValue {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (D : Set ℂ) (S : PacketSource E sign j H) :
    PacketSource E sign j H := by
  have original (z : ℂ) (hz : D.indicator S.value z ≠ 0) : S.value z ≠ 0 := by
    by_cases h : z ∈ D
    · rwa [Set.indicator_of_mem h] at hz
    · exact absurd (Set.indicator_of_notMem h _) hz
  exact { S with
    value := D.indicator S.value
    support := fun z hz => S.support (original z hz)
    cost_comparison := fun z hz hr hv => S.cost_comparison z hz hr (original z hv)
    cost_positive := fun z hz hr hv => S.cost_positive z hz hr (original z hv)
    estimate := by
      intro z hz hr
      by_cases h : z ∈ D
      · rw [Set.indicator_of_mem h]
        exact S.estimate z hz hr
      · rw [Set.indicator_of_notMem h,norm_zero]
        exact mul_nonneg S.prefactor_positive.le (Real.exp_pos _).le }

/-- A nonzero inherited term occurs on the original source region.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
private theorem active_of_indicator {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)} {B : UniformPacketBounds T E}
    (src : PacketSourceIndex B) {z : ℂ}
    (hv : ((T.test src.member).sourceRegion B.threshold src.sign src.band src.atom).indicator
      src.term.value z ≠ 0) : z ∈ src.active := by
  by_cases h : z ∈ (T.test src.member).sourceRegion B.threshold src.sign src.band src.atom
  · rw [Set.indicator_of_mem h] at hv
    exact ⟨h,hv⟩
  · exact absurd (Set.indicator_of_notMem h _) hv

section Overlay

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) (T : PacketTest F n b O)
  (context : PacketEvaluation C
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e, PacketEvaluation (A.core e)
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e, (source e).lift = context.lift)

local notation "Output" => framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands

/-- Every non-raw context atom retains its actual domain on the polynomial frame. -/
theorem frameContextAtom_domain (a : PacketAtom C) (hn : ∀ sign α, a ≠ .raw sign α) :
    (frameContextAtom A p a).domain Output = a.domain context := by
  cases a with
  | raw sign α => exact (hn sign α rfl).elim
  | backgroundRaw _ _ _ => rfl
  | background _ _ _ => rfl
  | logarithm _ _ _ => rfl
  | cutoff _ => rfl

/-- Independent and path defects of copied context atoms agree as functions. -/
theorem frameContextAtom_defect (a : PacketAtom C) (hn : ∀ sign α, a ≠ .raw sign α)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect ((frameContextAtom A p a).evaluation Output) word direction =
      liftedDefect (a.evaluation context) word direction := by
  cases a with
  | raw sign α => exact (hn sign α rfl).elim
  | backgroundRaw _ _ _ => cases direction <;> rfl
  | background _ _ _ => cases direction <;> rfl
  | logarithm _ _ _ => cases direction <;> rfl
  | cutoff _ => cases direction <;> rfl

end Overlay

section Family

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)
  (Bctx : DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
  (H : RateThreshold m)
  (hready : ∀ i u, H.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u)

local notation "Output" => fun i => framePolyOverlayEvaluation A p R X O hsrc hXO hRO
  (T.test i) (context i) (fun e => source e i) (fun e => bands e i)

/-- The actual context bounds supply every inherited source contract at any stronger threshold. -/
def frameInheritedSourceContract : FrameInheritedSourceContract A p
    (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) Bctx Output H := by
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O
      (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
  let requested (sign : Bool) (j : Fin m) (a : PacketAtom C)
      (ha : RequestedSourceObject (R.frameOverlay O) sign j (frameContextAtom A p a)) :=
    frameContextAtom_requested A p hRX sign j a ha
  let old (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom C)
      (ha : RequestedSourceObject (R.frameOverlay O) sign j (frameContextAtom A p a))
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.frameOverlay O).derivatives)
      (direction : DefectDirection (n + k)) :=
    Bctx.sources i sign j a (requested sign j a ha) word (hRX.2.2.1 hw) direction
  let region (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom C) :=
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).sourceRegion
      Bctx.threshold sign j a
  have subset (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom C)
      (hn : ∀ side α, a ≠ .raw side α) :
      ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hRO)).sourceRegion
        H sign j (frameContextAtom A p a) ⊆ region i sign j a := by
    intro z hz
    refine ⟨⟨hz.1.1,hz.1.2.1,hready i z.re hz.1.2.2⟩,?_⟩
    have d := hz.2
    cases a with
    | raw side α => exact (hn side α rfl).elim
    | backgroundRaw l side α =>
      obtain ⟨v,hv,hs,hb,hl,ho,hr⟩ := d
      exact ⟨v,hRX.2.2.2.1 v hv,hs,hb,hl,ho,hr⟩
    | background => trivial
    | logarithm => trivial
    | cutoff => trivial
  let decomp (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom C)
      (ha : RequestedSourceObject (R.frameOverlay O) sign j (frameContextAtom A p a))
      (hn : ∀ sign α, a ≠ .raw sign α)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.frameOverlay O).derivatives)
      (direction : DefectDirection (n + k)) :
      SourceDecomposition (Output i) sign j (frameContextAtom A p a) word direction H :=
    { count := (old i sign j a ha word hw direction).count
      source := fun q => restrictInheritedValue (region i sign j a)
        (frameContextSource A p R X O hsrc hXO hRO (T.test i)
          (context i) (fun e => source e i) (fun e => bands e i) (hready i)
          ((old i sign j a ha word hw direction).source q))
      atom_domain := by
        rw [frameContextAtom_domain A p R X O hsrc hXO hRO (T.test i)
          (context i) (fun e => source e i) (fun e => bands e i) a hn]
        exact (subset i sign j a hn).trans (old i sign j a ha word hw direction).atom_domain
      exact_sum := fun z hz => by
        rw [frameContextAtom_defect A p R X O hsrc hXO hRO (T.test i)
          (context i) (fun e => source e i) (fun e => bands e i) a hn word direction]
        have hit := subset i sign j a hn hz
        refine ((old i sign j a ha word hw direction).exact_sum z hit).trans ?_
        apply Finset.sum_congr rfl
        intro q _
        exact (Set.indicator_of_mem hit ((old i sign j a ha word hw direction).source q).value).symm
      root_count := (old i sign j a ha word hw direction).root_count }
  refine {
    sources := decomp
    inherited := ?_
    inherited_term := ?_
    source_count := ?_
    source_precision := ?_
    source_prefactor := ?_
    source_cost_lower := ?_ }
  · intro i sign j a ha hn word hw direction q
    let origin : PacketSourceIndex Bctx.toUniformPacketBounds :=
      ⟨i, sign, j, a, requested sign j a ha, word, hRX.2.2.1 hw, direction, q⟩
    exact {
      term := (decomp i sign j a ha hn word hw direction).source q
      origin := origin
      member_eq := rfl
      sign_eq := rfl
      band_eq := rfl
      mechanism_eq := HEq.rfl
      joinIndex_eq := frameMechanismMap_joinIndex (D := framePolyCore A p) Sum.inl
        origin.term.mechanism
      value_eq := rfl
      cost_eq := rfl
      costLower_eq := rfl
      precision_eq := rfl
      prefactor_eq := rfl
      active_origin := fun _ _ _ hval => active_of_indicator origin hval }
  · intros; rfl
  · intro i sign j a ha hn word hw direction
    exact Bctx.source_count i sign j a (requested sign j a ha) word (hRX.2.2.1 hw) direction
  · intro i sign j a ha hn word hw direction q
    exact Bctx.source_precision i sign j a (requested sign j a ha) word (hRX.2.2.1 hw) direction q
  · intro i sign j a ha hn word hw direction q
    exact Bctx.source_prefactor i sign j a (requested sign j a ha) word (hRX.2.2.1 hw) direction q
  · intro i sign j a ha hn word hw direction q
    exact Bctx.source_cost_lower i sign j a (requested sign j a ha) word (hRX.2.2.1 hw) direction q

end Family

end Hilbert16.FramePolynomial
