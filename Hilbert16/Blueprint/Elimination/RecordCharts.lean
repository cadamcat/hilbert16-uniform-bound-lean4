import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.CommonFlags
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.InverseScaleBounds
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-!
# Full-dimensional charts with auxiliary record outputs

The square inverse map retains exogenous inputs and fixes original free
inputs. Records are auxiliary outputs of this map. Every active ordinary
input is an explicit variable coordinate, and the remaining variable slots
are new free inputs.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- A full-dimensional chart at fixed exogenous parameters. Ordinary slots
outside the declared exogenous block are all active. The variable coordinates
have exactly the original ordinary dimension; record outputs do not enlarge
that dimension. Source: `05-elimination.tex:84–98,627–673`. -/
structure FullPacketChart {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) where
  Tag : Type
  scaleCount : ℕ
  freeCount : ℕ
  activeOrdinary : ℕ
  exogenousOrdinary : ℕ
  exogenousFree : ℕ
  signature : FlagSignature scaleCount freeCount
  ordinaryPoint : Space (activeOrdinary + exogenousOrdinary)
  field : RealPacketField Tag signature (activeOrdinary + exogenousOrdinary) ordinaryPoint
  positive : field.Positive
  chart : AnchoredPacketMap P A field
  coordinates : Space ((activeOrdinary + exogenousOrdinary) + freeCount) ≃L[ℝ]
    (Space n × Space k × Space (exogenousOrdinary + exogenousFree))
  activeSlot : Fin activeOrdinary ↪ Fin n
  active_ordinary : ∀ x j, (coordinates x).1 (activeSlot j) =
    field.ordinaryInput x (Fin.castAdd exogenousOrdinary j)
  variable_free : ∀ j, j ∉ Set.range activeSlot → ∃ l : Fin freeCount,
    l ∉ Set.range chart.oldFree ∧ ∀ x, (coordinates x).1 j = field.freeInput x l
  old_free : ∀ x j, (coordinates x).2.1 j = field.freeInput x (chart.oldFree j)
  exogenous_ordinary : ∀ x j, (coordinates x).2.2 (Fin.castAdd exogenousFree j) =
    field.ordinaryInput x (Fin.natAdd activeOrdinary j)
  exogenousFreeSlot : Fin exogenousFree ↪ Fin freeCount
  exogenous_free : ∀ x j, (coordinates x).2.2 (Fin.natAdd exogenousOrdinary j) =
    field.freeInput x (exogenousFreeSlot j)
  recordCount : ℕ
  record : Space ((activeOrdinary + exogenousOrdinary) + freeCount) → Space recordCount
  record_analytic : AnalyticOnNhd ℝ record field.core.realDomain
  /-- A packet record is an output of the chart recipe. Its datum retains the
  certified later starts and narrower rebase domains of source packets.
  Source: `05-elimination.tex:84–98,233–239`; `03-separation.tex:91–112`. -/
  record_origin : ∀ j : Fin recordCount,
    (∃ l : Fin freeCount, l ∉ Set.range chart.oldFree ∧
      l ∉ Set.range exogenousFreeSlot ∧ ∀ x ∈ field.core.realDomain,
        record x j = field.freeInput x l) ∨
    (∃ Q : RealPacketField Tag signature (activeOrdinary + exogenousOrdinary) ordinaryPoint,
      Q.Positive ∧ SamePacketFlag field Q ∧ field.core.realDomain ⊆ Q.core.realDomain ∧
        (∃ D : PacketData Q.core,
          CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
            CertifiedFamilyRebaseDomains D.uniform_forward_anchors) ∧
        ∀ x ∈ field.core.realDomain, record x j = Q.value x)

/-- The actual ordinary outputs of a packet chart have full positive packet
data and specified limiting germs. Source: `05-elimination.tex:475–493,580–588`. -/
structure OrdinaryChartCoordinates {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (C : FullPacketChart P A) where
  coordinate : Fin n → RealPacketField C.Tag C.signature
    (C.activeOrdinary + C.exogenousOrdinary) C.ordinaryPoint
  positive : ∀ i, (coordinate i).Positive
  flag : ∀ i, SamePacketFlag C.field (coordinate i)
  room : ∀ i, C.field.core.realDomain ⊆ (coordinate i).core.realDomain
  actual : ∀ i x, x ∈ C.field.core.realDomain →
    (coordinate i).value x = P.ordinaryInput (C.chart.map x) i
  limiting : ∀ i, OrdinaryPacketLimit (coordinate i)
  limiting_hit : ∀ i, (limiting i).value C.ordinaryPoint = b i

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- Source variables and exogenous inputs, with the original free inputs
fixed at the selected anchor. -/
def FullPacketChart.assemble (C : FullPacketChart P A) (q : ℕ)
    (z : Space (n + (C.exogenousOrdinary + C.exogenousFree))) :=
  C.coordinates.symm (sourceBlock (n := n) z,
    (C.coordinates (C.chart.anchors.point q)).2.1, unknownBlock (n := n) z)

def FullPacketChart.parameterAnchor (C : FullPacketChart P A) (q : ℕ) :
    Space (n + (C.exogenousOrdinary + C.exogenousFree)) :=
  Fin.append (C.coordinates (C.chart.anchors.point q)).1
    (C.coordinates (C.chart.anchors.point q)).2.2

def FullPacketChart.parameterDomain (C : FullPacketChart P A) (q : ℕ) :=
  {z | C.assemble q z ∈ C.field.core.realDomain}

/-- The inverse problem is square: physical ordinary outputs together with
the retained exogenous inputs. Original free inputs are held fixed. -/
def FullPacketChart.parameterMap (C : FullPacketChart P A) (q : ℕ)
    (z : Space (n + (C.exogenousOrdinary + C.exogenousFree))) :
    Space (n + (C.exogenousOrdinary + C.exogenousFree)) :=
  Fin.append (P.ordinaryInput (C.chart.map (C.assemble q z))) (unknownBlock (n := n) z)

def FullPacketChart.parameterRecords (C : FullPacketChart P A) (q : ℕ)
    (z : Space (n + (C.exogenousOrdinary + C.exogenousFree))) : Space C.recordCount :=
  C.record (C.assemble q z)

/-- Restrict a numerical width to a specified increasing subsequence. -/
def NumericalWidth.subsequence (r : NumericalWidth) (index : ℕ → ℕ)
    (hindex : StrictMono index) : NumericalWidth where
  value q := r.value (index q)
  positive q := r.positive (index q)
  small q := r.small (index q)
  tends_zero := r.tends_zero.comp hindex.tendsto_atTop

/-- All finite conditioning powers can be fixed before a later accuracy
request. Records have their own forward powers. -/
structure ChartPowers where
  availableSource : ℕ
  inverseJacobian : ℕ
  forward : ℕ → ℕ
  record : ℕ → ℕ
  inverseSource : ℕ
  image : ℕ
  inverseDerivative : ℕ → ℕ

/-- Actual power conditioning on retained source and image neighborhoods.
This record concerns maps and record outputs, not denominator multiplicities
inside a chosen finite formula. Source: `05-elimination.tex:649–673,891–941`. -/
structure ConditionedPacketChart (r : NumericalWidth) (C : FullPacketChart P A)
    (k : ℕ) (powers : ChartPowers) where
  bounds : InverseScaleBounds r C.parameterMap C.parameterAnchor k
    powers.availableSource powers.inverseJacobian powers.forward
  domain_retained : ∀ q, bounds.domain q ⊆ C.parameterDomain q
  constant : ℝ
  constant_positive : 0 < constant
  record_bound : ∀ q j, 1 ≤ j → j ≤ max k 2 → ∀ x,
    x ∈ Metric.ball (C.parameterAnchor q)
      (bounds.sourceConstant * r.value q ^ powers.availableSource) →
      ‖iteratedFDeriv ℝ j (C.parameterRecords q) x‖ ≤ constant * (r.value q ^ powers.record j)⁻¹
  sourceConstant : ℝ
  imageConstant : ℝ
  inverseConstant : ℝ
  sourceConstant_positive : 0 < sourceConstant
  imageConstant_positive : 0 < imageConstant
  inverseConstant_positive : 0 < inverseConstant
  inverse_source : ∀ᶠ q in atTop,
    Metric.ball (C.parameterAnchor q) (sourceConstant * r.value q ^ powers.inverseSource) ⊆
      bounds.domain q
  inverse : ∀ᶠ q in atTop,
    Nonempty (PowerInverse (C.parameterMap q) (C.parameterAnchor q) (r.value q)
      (sourceConstant * r.value q ^ powers.inverseSource)
      (imageConstant * r.value q ^ powers.image) (2 * bounds.constant) k
      powers.inverseJacobian powers.inverseDerivative inverseConstant)

/-- The active ordinary count cannot exceed the original ordinary dimension.
Every active slot is an actual source variable, rather than an exogenous label.
Source: `05-elimination.tex:84–98,635,640`. -/
theorem FullPacketChart.active_le (C : FullPacketChart P A) : C.activeOrdinary ≤ n := by
  simpa using Fintype.card_le_of_injective C.activeSlot C.activeSlot.injective

/-- A fiber source in the retained inverse domain maps to the actual original
domain and has the original field value. Source: `05-elimination.tex:383–400`. -/
theorem ConditionedPacketChart.actual_pullback {r : NumericalWidth} {C : FullPacketChart P A}
    {k : ℕ} {powers : ChartPowers} (B : ConditionedPacketChart r C k powers)
    {q : ℕ} {z : Space (n + (C.exogenousOrdinary + C.exogenousFree))}
    (hz : z ∈ B.bounds.domain q) :
    C.chart.map (C.assemble q z) ∈ P.core.realDomain ∧
      C.field.value (C.assemble q z) = P.value (C.chart.map (C.assemble q z)) := by
  have hm := B.domain_retained q hz
  exact ⟨C.chart.admissible _ hm, C.chart.actual_pullback _ hm⟩

/-- Canonical coordinate equivalence for an identity full packet chart with
`activeOrdinary = n`, `exogenousOrdinary = 0`, and `exogenousFree = 0`. -/
def identityChartCoordinates (n k : ℕ) :
    Space ((n + 0) + k) ≃L[ℝ] (Space n × Space k × Space (0 + 0)) where
  toFun x := (sourceBlock (n := n) (p := k) x, unknownBlock (n := n) (p := k) x, 0)
  invFun p := Fin.append p.1 p.2.1
  left_inv x := by
    funext i
    exact Fin.addCases (fun j => by simp [sourceBlock]) (fun j => by simp [unknownBlock]) i
  right_inv p := by
    rcases p with ⟨u, v, w⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j; exact Fin.append_left u v j
    · funext j; exact Fin.append_right u v j
    · funext j; exact Fin.elim0 j
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j; exact Fin.elim0 j
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j; exact Fin.elim0 j
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)
    · exact continuous_pi fun j => continuous_apply (Fin.castAdd k j)
    · exact continuous_pi fun j => continuous_apply (Fin.natAdd n j)
  continuous_invFun := by
    refine continuous_pi fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)

/-- The identity full packet chart on `P` at anchor witness `A`, with all `n`
ordinary coordinates active and no exogenous or record slots. -/
def FullPacketChart.identity (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (A : PacketRegimeWitness P.core) : FullPacketChart P A where
  Tag := Tag
  scaleCount := m
  freeCount := k
  activeOrdinary := n
  exogenousOrdinary := 0
  exogenousFree := 0
  signature := F
  ordinaryPoint := b
  field := P
  positive := hpositive
  chart := AnchoredPacketMap.identity P A
  coordinates := identityChartCoordinates n k
  activeSlot := Function.Embedding.refl (Fin n)
  active_ordinary _ _ := rfl
  variable_free j hj := (hj ⟨j, rfl⟩).elim
  old_free _ _ := rfl
  exogenous_ordinary _ j := Fin.elim0 j
  exogenousFreeSlot := ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  exogenous_free _ j := Fin.elim0 j
  recordCount := 0
  record _ := 0
  record_analytic _ _ := analyticAt_const
  record_origin j := Fin.elim0 j

@[simp] theorem FullPacketChart.identity_assemble (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (A : PacketRegimeWitness P.core) (q : ℕ)
    (z : Space (n + (0 + 0))) :
    (FullPacketChart.identity P hpositive A).assemble q z =
      Fin.append (sourceBlock (n := n) (p := 0) z) (P.freeInput (A.point q)) := rfl

@[simp] theorem FullPacketChart.identity_parameterAnchor (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (A : PacketRegimeWitness P.core) (q : ℕ) :
    (FullPacketChart.identity P hpositive A).parameterAnchor q =
      P.ordinaryInput (A.point q) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
  change Fin.append (sourceBlock (n := n) (p := k) (A.point q)) 0 (Fin.castAdd 0 j) =
    P.ordinaryInput (A.point q) j
  rw [Fin.append_left]
  rfl

@[simp] theorem FullPacketChart.identity_parameterDomain (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (A : PacketRegimeWitness P.core) (q : ℕ) :
    (FullPacketChart.identity P hpositive A).parameterDomain q = P.core.ordinaryDomain := by
  ext z
  let w : Space (n + k) :=
    Fin.append (sourceBlock (n := n) (p := 0) z) (P.freeInput (A.point q))
  have hfree : P.freeInput (A.point q) ∈ P.core.freeDomain :=
    ((P.core.real_domain_product (A.point q)).mp (A.admissible q)).2
  have hord : P.ordinaryInput w = z := by
    funext j
    change Fin.append (sourceBlock (n := n) (p := 0) z) (P.freeInput (A.point q))
      (Fin.castAdd k j) = z j
    rw [Fin.append_left]
    rfl
  have hfr : P.freeInput w = P.freeInput (A.point q) := by
    funext j
    change Fin.append (sourceBlock (n := n) (p := 0) z) (P.freeInput (A.point q))
      (Fin.natAdd n j) = P.freeInput (A.point q) j
    exact Fin.append_right _ _ j
  have hprod : w ∈ P.core.realDomain ↔
      P.ordinaryInput w ∈ P.core.ordinaryDomain ∧ P.freeInput w ∈ P.core.freeDomain :=
    P.core.real_domain_product w
  change w ∈ P.core.realDomain ↔ z ∈ P.core.ordinaryDomain
  rw [hprod, hord, hfr]
  exact and_iff_left hfree

@[simp] theorem FullPacketChart.identity_parameterMap (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (A : PacketRegimeWitness P.core) (q : ℕ) :
    (FullPacketChart.identity P hpositive A).parameterMap q = id := by
  funext z i
  refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
  change Fin.append (P.ordinaryInput (Fin.append (sourceBlock (n := n) (p := 0) z)
    (P.freeInput (A.point q)))) (unknownBlock (n := n) (p := 0) z) (Fin.castAdd 0 j) = z j
  rw [Fin.append_left]
  change Fin.append (sourceBlock (n := n) (p := 0) z) (P.freeInput (A.point q))
    (Fin.castAdd k j) = z j
  rw [Fin.append_left]
  rfl

@[simp] theorem FullPacketChart.identity_parameterRecords (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (A : PacketRegimeWitness P.core) (q : ℕ) :
    (FullPacketChart.identity P hpositive A).parameterRecords q = 0 := rfl

/-- Because every anchor `A.point q` lies in `P.core.realDomain` and its ordinary
projection converges to `b ∈ P.core.ordinaryDomain`, a single positive radius
fits inside `P.core.ordinaryDomain` around every anchor simultaneously. -/
theorem PacketRegimeWitness.exists_uniform_ordinary_ball
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) :
    ∃ R : ℝ, 0 < R ∧ ∀ q, Metric.ball (P.ordinaryInput (A.point q)) R ⊆ P.core.ordinaryDomain := by
  obtain ⟨R₀, hR₀, hball₀⟩ :=
    Metric.isOpen_iff.mp P.core.ordinaryDomain_open b P.core.ordinary_contains
  have hconv : ∀ᶠ q in atTop, P.ordinaryInput (A.point q) ∈ Metric.ball b (R₀ / 2) :=
    A.ordinary_converges.eventually (Metric.ball_mem_nhds b (half_pos hR₀))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hconv
  have hmem : ∀ q, P.ordinaryInput (A.point q) ∈ P.core.ordinaryDomain :=
    fun q => ((P.core.real_domain_product (A.point q)).mp (A.admissible q)).1
  choose rad hrad_pos hrad_sub using fun q =>
    Metric.isOpen_iff.mp P.core.ordinaryDomain_open (P.ordinaryInput (A.point q)) (hmem q)
  have hfin : ∀ m : ℕ, ∃ R : ℝ, 0 < R ∧ R ≤ R₀ / 2 ∧ ∀ q < m, R ≤ rad q := by
    intro m
    induction m with
    | zero => exact ⟨R₀ / 2, half_pos hR₀, le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨Rm, hRm_pos, hRm_le, hRm_lt⟩ := ih
      refine ⟨min Rm (rad m), lt_min hRm_pos (hrad_pos m), (min_le_left _ _).trans hRm_le, ?_⟩
      intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
      · exact (min_le_left _ _).trans (hRm_lt q hlt)
      · exact min_le_right _ _
  obtain ⟨R, hR_pos, hR_le, hR_lt⟩ := hfin N
  refine ⟨R, hR_pos, ?_⟩
  intro q
  by_cases hq : q < N
  · exact (Metric.ball_subset_ball (hR_lt q hq)).trans (hrad_sub q)
  · intro z hz
    apply hball₀
    rw [Metric.mem_ball] at hz ⊢
    have hqN : dist (P.ordinaryInput (A.point q)) b < R₀ / 2 :=
      Metric.mem_ball.mp (hN q (Nat.le_of_not_lt hq))
    have htri : dist z b ≤ dist z (P.ordinaryInput (A.point q)) + dist (P.ordinaryInput (A.point q)) b :=
      dist_triangle _ _ _
    linarith

private theorem norm_iteratedFDeriv_id_le_one {d : ℕ} {j : ℕ} (hj : 1 ≤ j) (x : Space d) :
    ‖iteratedFDeriv ℝ j (id : Space d → Space d) x‖ ≤ 1 := by
  rcases j with _ | _ | j
  · omega
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · have hsucc : iteratedFDeriv ℝ (j + 1 + 1) (id : Space d → Space d) x = 0 := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, fderiv_id, LinearIsometryEquiv.map_eq_zero_iff]
      exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)
        (ContinuousLinearMap.id ℝ (Space d))) x
    rw [hsucc, norm_zero]
    exact zero_le_one

/-- The identity map on `Space d` has a canonical `PowerInverse` with zero exponents. -/
def PowerInverse.ofId {d : ℕ} (anchor : Space d) (r R : ℝ) (k : ℕ) :
    PowerInverse (id : Space d → Space d) anchor r R R (2 * 1) k 0 (fun _ => 0) 1 where
  inverse := id
  smooth := contDiff_id.contDiffOn
  maps_to _ hy := hy
  right_inverse _ _ := rfl
  left_inverse _ _ _ := rfl
  injective := Function.injective_id.injOn
  correction y _ := by
    simp only [id_eq, pow_zero, inv_one, mul_one]
    linarith [norm_nonneg (y - anchor)]
  derivative_bound j hj1 _ y _ := by
    simp only [pow_zero, inv_one, mul_one]
    exact norm_iteratedFDeriv_id_le_one hj1 y

/-- The identity full packet chart is power-conditioned at every order and
for every numerical width with all conditioning exponents equal to zero. -/
theorem ConditionedPacketChart.ofIdentity (r : NumericalWidth)
    (P : RealPacketField Tag F n b) (hpositive : P.Positive)
    (A : PacketRegimeWitness P.core) (kOrder : ℕ) :
    Nonempty (ConditionedPacketChart r (FullPacketChart.identity P hpositive A) kOrder
      ⟨0, 0, fun _ => 0, fun _ => 0, 0, 0, fun _ => 0⟩) := by
  let C := FullPacketChart.identity P hpositive A
  obtain ⟨R, hR, hball⟩ := PacketRegimeWitness.exists_uniform_ordinary_ball P A
  have hroom : ∀ q, Metric.ball (C.parameterAnchor q) (R * r.value q ^ 0) ⊆ C.parameterDomain q := by
    intro q z hz
    rw [FullPacketChart.identity_parameterDomain]
    rw [FullPacketChart.identity_parameterAnchor, pow_zero, mul_one] at hz
    exact hball q hz
  let bounds : InverseScaleBounds r C.parameterMap C.parameterAnchor kOrder 0 0 (fun _ => 0) := {
    domain := C.parameterDomain
    domain_open := fun q => by
      rw [FullPacketChart.identity_parameterDomain]
      exact P.core.ordinaryDomain_open
    sourceConstant := R
    sourceConstant_positive := hR
    source_room := hroom
    smooth := fun q => by
      rw [FullPacketChart.identity_parameterMap]
      exact contDiff_id.contDiffOn
    linearization := fun _ => ContinuousLinearEquiv.refl ℝ (Space (n + (0 + 0)))
    derivative := fun q => by
      rw [FullPacketChart.identity_parameterMap, fderiv_id]
      rfl
    constant := 1
    constant_positive := one_pos
    inverse_bound := fun q => by
      simp only [pow_zero, inv_one, mul_one]
      exact ContinuousLinearMap.norm_id_le
    forward_bound := fun q j hj1 _ x _ => by
      rw [FullPacketChart.identity_parameterMap]
      simp only [pow_zero, inv_one, mul_one]
      exact norm_iteratedFDeriv_id_le_one hj1 x
  }
  refine ⟨{
    bounds := bounds
    domain_retained := fun _ => Subset.rfl
    constant := 1
    constant_positive := one_pos
    record_bound := fun q j _ _ x _ => by
      have hzero : iteratedFDeriv ℝ j (C.parameterRecords q) x = 0 := by
        ext v i
        exact Fin.elim0 i
      rw [hzero, norm_zero]
      simp
    sourceConstant := R
    imageConstant := R
    inverseConstant := 1
    sourceConstant_positive := hR
    imageConstant_positive := hR
    inverseConstant_positive := one_pos
    inverse_source := Eventually.of_forall hroom
    inverse := Eventually.of_forall fun q => by
      rw [FullPacketChart.identity_parameterMap]
      exact ⟨PowerInverse.ofId (C.parameterAnchor q) (r.value q) (R * r.value q ^ 0) kOrder⟩
  }⟩

#print axioms FullPacketChart.active_le
#print axioms ConditionedPacketChart.actual_pullback
#print axioms FullPacketChart.identity
#print axioms PacketRegimeWitness.exists_uniform_ordinary_ball
#print axioms ConditionedPacketChart.ofIdentity

end Hilbert16.Blueprint.Elimination
