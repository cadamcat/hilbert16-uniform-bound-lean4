import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Coupled prefixes and retained angular domains

A finite selected prefix determines the normalized raw formula in each band.
Coupling replaces only inner bands and uses the retained local cutoff rules.
Its actual supported defects are fixed before a weight parameter is varied.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def prefixCoefficients {m : ℕ} (ν : Space m) (j : Fin m) : Space j.val :=
  fun i => ν ⟨i.val, lt_trans i.isLt j.isLt⟩

/-- An earlier terminal leaf differs first before the selected prefix ends. -/
def EarlierThanPrefix {m : ℕ} (ν ell : Space m) (p : ℕ) : Prop :=
  ∃ j : Fin m, j.val < p ∧ (∀ i : Fin m, i < j → ν i = ell i) ∧ ν j < ell j

def ZeroSubtree {m n : ℕ} {b : Space n} (T : PacketTree m n b) (α : PacketLabel m) : Prop :=
  ∀ sign ν, (∀ i : Fin α.1.val,
    exponentCoordinates m ν ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ α.1.isLt)⟩ = α.2 i) →
      (T.array sign).coeff ν = 0

def EarlierSubtreesZero {m n : ℕ} {b : Space n} (T : PacketTree m n b)
    (ell : Space m) (p : ℕ) : Prop :=
  ∀ sign ν, EarlierThanPrefix (exponentCoordinates m ν) ell p → (T.array sign).coeff ν = 0

/-- The current band normalizes only the already selected later prefix. -/
def coupledFormula {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j p : Fin m) (ell : Space m) : PacketFormula C :=
  .mul (.atom (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (PacketFormula.normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0))

/-- Inner bands stop at their selected good joins; the outer band reaches its
own side. Source: 03-separation.tex:270–294. -/
def coupledDomain {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (p : Fin m) : Set ℂ :=
  {z | ∃ j : Fin m, j ≤ p ∧ z ∈ (G.room sign j).domain ∧
    (if j < p then signedHeight sign z < (G.room sign j).good z.re +
      (G.room sign j).collarWidth z.re else signedHeight sign z < (G.room sign p).side z.re)}

/-- Every room point lies past the common start. -/
theorem AngularGeometry.commonStart_lt_of_mem_room {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) : G.commonStart < z.re := by
  rw [← G.common_start sign j]
  exact hz.1

/-- Every point of a coupled domain lies past the common start. -/
theorem AngularGeometry.commonStart_lt_of_mem_coupledDomain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {p : Fin m} {z : ℂ}
    (hz : z ∈ coupledDomain G sign p) : G.commonStart < z.re := by
  obtain ⟨j, _, hband, _⟩ := hz
  exact G.commonStart_lt_of_mem_room hband

def coupledInterior {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j p : Fin m) : Set ℂ :=
  {z ∈ (G.room sign j).domain |
    (∀ h : 0 < j.val,
      (G.room sign ⟨j.val - 1, by omega⟩).good z.re +
        (G.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re < signedHeight sign z) ∧
    (j < p → signedHeight sign z < (G.room sign j).good z.re -
      (G.room sign j).collarWidth z.re)}

/-- Pure-piece regions include the two collar endpoints. The open collar
continues to be the interpolation region. Source: 03-separation.tex:270–294. -/
def coupledClosedInterior {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j p : Fin m) : Set ℂ :=
  {z ∈ (G.room sign j).domain |
    (∀ h : 0 < j.val,
      (G.room sign ⟨j.val - 1, by omega⟩).good z.re +
        (G.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re ≤ signedHeight sign z) ∧
    (j < p → signedHeight sign z ≤ (G.room sign j).good z.re -
      (G.room sign j).collarWidth z.re)}

/-- An auxiliary seam cutoff is a selected smooth function on the actual
collar. It is independent of labels in the primitive raw atlas.
Source: 03-separation.tex:270–294. -/
structure SeamCutoff (domain : Set ℂ) where
  value : ℂ → ℂ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) value domain
  real_range : ∀ z ∈ domain, value z ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1

/-- One finite coupling, with the actual local interpolation formulas and
source terms. Source: 03-separation.tex:270–294,1065–1116. -/
structure CoupledPacket {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (p : Fin m) (ell : Space m)
    (H : RateThreshold m) where
  normalization_dominance : 2 + (∑ j, |ell j|) ≤ T.geometry.sideWeight
  /-- A piece uses the intersection of its angular room and its actual
  open raw domain. Source: 03-separation.tex:115–147,270–294. -/
  piece : ∀ j : Fin m, j ≤ p →
    FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
  /-- The inner pieces reach through the selected join collar. The outer
  piece reaches its side. Source: 03-separation.tex:270–294, 04-calculus.tex:46–77. -/
  piece_domain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
    (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re) →
    z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩
  value : ℂ → ℂ
  /-- Gluing is smooth near each usable point, including the seam.
  Source: 03-separation.tex:270–294,1335–1374. -/
  smooth : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re → ContDiffAt ℝ 1 value z
  /-- The central piece is holomorphic near the retained real ray.
  Source: 03-separation.tex:115–120,270–284. -/
  central_holomorphic : ∀ z ∈ coupledInterior T.geometry sign C.firstBand p ∩
    coupledDomain T.geometry sign p, T.InWindow H z.re → AnalyticAt ℂ value z
  /-- The comparison uses the selected pieces at the same admitted time.
  Source: 03-separation.tex:174–205,270–294 and 04-calculus.tex:46–77. -/
  interior_identity : ∀ j (hj : j ≤ p) z,
    z ∈ coupledInterior T.geometry sign j p → z ∈ coupledDomain T.geometry sign p → T.InWindow H z.re →
      value z = (piece j hj).jet [] z
  /-- The comparison uses the selected pieces at the same admitted time.
  Source: 03-separation.tex:174–205,270–294 and 04-calculus.tex:46–77. -/
  closed_interior_local : ∀ j (hj : j ≤ p) z,
    z ∈ coupledClosedInterior T.geometry sign j p → z ∈ coupledDomain T.geometry sign p → T.InWindow H z.re →
      value =ᶠ[𝓝 z] (piece j hj).jet []
  joinRule : ∀ j : Fin m, j < p → SeamCutoff (T.geometry.room sign j).collar
  join_left : ∀ j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re / 2 → (joinRule j hj).value z = 0
  join_right : ∀ j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
      signedHeight sign z → (joinRule j hj).value z = 1
  /-- The comparison uses the selected pieces at the same admitted time.
  Source: 03-separation.tex:174–205,270–294 and 04-calculus.tex:46–77. -/
  interpolation : ∀ j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    z ∈ coupledDomain T.geometry sign p → T.InWindow H z.re →
    value z = (1 - (joinRule j hj).value z) * (piece j hj.le).jet [] z +
      (joinRule j hj).value z *
        (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z
  rate : Fin m → ℂ → ℂ
  rate_smooth : ∀ l, p ≤ l → ContDiffOn ℝ 1 (rate l) (coupledDomain T.geometry sign p)
  rate_piece : ∀ j (hj : j ≤ p) l z, p ≤ l →
    z ∈ coupledInterior T.geometry sign j p → z ∈ coupledDomain T.geometry sign p →
      rate l z = (T.geometry.determination sign j).scale l z
  rate_interpolation : ∀ j (hj : j < p) l z, p ≤ l →
    z ∈ (T.geometry.room sign j).collar → z ∈ coupledDomain T.geometry sign p →
      rate l z = (1 - (joinRule j hj).value z) *
        (T.geometry.determination sign j).scale l z +
        (joinRule j hj).value z *
          (T.geometry.determination sign ⟨j.val + 1, by omega⟩).scale l z
  closed_rate_local : ∀ j (hj : j ≤ p) l z, p ≤ l →
    z ∈ coupledClosedInterior T.geometry sign j p → z ∈ coupledDomain T.geometry sign p →
      rate l =ᶠ[𝓝 z] (T.geometry.determination sign j).scale l
  cover : ∀ z ∈ coupledDomain T.geometry sign p,
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior T.geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (T.geometry.room sign j).collar
  joinConstant : ℝ
  joinConstant_positive : 0 < joinConstant
  joinPrecision : ℝ
  joinPrecision_positive : 0 < joinPrecision
  /-- The comparison uses the selected pieces at the same admitted time.
  Source: 03-separation.tex:174–205,270–294 and 04-calculus.tex:46–77. -/
  join_error : ∀ j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    T.InWindow H z.re →
    ‖(piece j hj.le).jet [] z -
      (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
      joinConstant * Real.exp (-joinPrecision * T.path.joinCost j z.re)
  sourceCount : ℕ
  sourceBand : Fin sourceCount → Fin m
  sourceBand_le : ∀ q, sourceBand q ≤ p
  source : ∀ q, PacketSource E sign (sourceBand q) H
  source_in_band : ∀ q, Function.support (source q).value ⊆
    (T.geometry.room sign (sourceBand q)).domain
  source_stops_at_join : ∀ q z, (source q).value z ≠ 0 → sourceBand q < p →
    signedHeight sign z ≤ (T.geometry.room sign (sourceBand q)).good z.re +
      (T.geometry.room sign (sourceBand q)).collarWidth z.re
  /-- The comparison uses the selected pieces at the same admitted time.
  Source: 03-separation.tex:174–205,270–294 and 04-calculus.tex:46–77. -/
  exact_defect : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
    fderiv ℝ value z Complex.I - Complex.I * fderiv ℝ value z 1 =
      ∑ q, (source q).value z

/-- A family uses one prefix and finite source budget. It need not use one
common safe column or one common time of return to a smaller ordinary box. -/
structure CoupledFamily {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (p : Fin m) (ell : Space m) where
  bounds : DifferentiatedPacketBounds A E
  packet : ∀ i sign, CoupledPacket (E i) sign p ell bounds.threshold
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  commonBound : ℝ
  commonBound_positive : 0 < commonBound
  source_count : ∀ i sign, (packet i sign).sourceCount ≤ sourceCount
  source_precision : ∀ i sign q, sourcePrecision ≤ ((packet i sign).source q).precision
  source_prefactor : ∀ i sign q, ((packet i sign).source q).prefactor ≤ commonBound
  source_cost : ∀ i sign q, sourcePrecision ≤ ((packet i sign).source q).costLower
  join_precision : ∀ i sign, sourcePrecision ≤ (packet i sign).joinPrecision
  join_constant : ∀ i sign, (packet i sign).joinConstant ≤ commonBound

/-- Propagated growth, including the side and common safe-column improvements.
Each member is estimated from its own window start, the working anchor less
the request backstep, moved by the growth backstep.
Source: 03-separation.tex:91–112,435–500,1335–1374. -/
structure CoupledGrowth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell) where
  constant : ℝ
  constant_positive : 0 < constant
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  source_ready : ∀ i u, threshold.Ready (A.test i).path u →
    G.bounds.threshold.Ready (A.test i).path u
  /-- The coupled growth estimate starts after the fixed loss of backward time.
  See 03-separation.tex:435–448,1380–1392. -/
  growth : ∀ i sign z, (A.test i).workingAnchor - R.backstep + backstep ≤ z.re →
    z ∈ coupledDomain (A.test i).geometry sign p →
    threshold.Ready (A.test i).path z.re →
    logPlusNorm ((G.packet i sign).value z) ≤
      constant * ((G.packet i sign).rate p z).re +
        constant * (A.test i).path.enteringExceptional p
  /-- The side estimate removes the entering exceptional term on that interval.
  See 03-separation.tex:435–448,1380–1392. -/
  side_growth : ∀ i sign z, (A.test i).workingAnchor - R.backstep + backstep ≤ z.re →
    z ∈ coupledDomain (A.test i).geometry sign p →
    z ∈ ((A.test i).geometry.room sign p).fringe →
    threshold.Ready (A.test i).path z.re →
    logPlusNorm ((G.packet i sign).value z) ≤
      constant * ((G.packet i sign).rate p z).re
  /-- Choose a common safe column for the two sides beyond the fixed backstep.
  See 03-separation.tex:435–448,1380–1392. -/
  safe_columns : ∀ i a, (A.test i).workingAnchor - R.backstep + backstep ≤ a →
    (∀ sign j, ((A.test i).geometry.room sign j).start < a) →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), threshold.Ready (A.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), ∀ sign z,
      z ∈ coupledDomain (A.test i).geometry sign p → z.re = u →
      threshold.Ready (A.test i).path z.re →
      logPlusNorm ((G.packet i sign).value z) ≤
        constant * ((G.packet i sign).rate p z).re

/-- Finite angular narrowing preserves the selected inner joins: on every inner
band its good contour, its collar width and its side are those of the original
geometry beyond both starts. Only domains are narrowed; previously chosen inner
functions are kept. Source: 03-separation.tex:93–94,105–106,1211–1218. -/
structure AngularNarrowing {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (p : Fin m) where
  geometry : AngularGeometry P
  domains : ∀ sign j, (geometry.room sign j).domain ⊆ (G.room sign j).domain
  logarithms : ∀ sign j, (geometry.determination sign j).logarithm =
    (G.determination sign j).logarithm
  backgrounds : ∀ sign j, (geometry.determination sign j).background =
    (G.determination sign j).background
  weight : G.sideWeight ≤ geometry.sideWeight
  power : geometry.sidePower ≤ G.sidePower
  inner_epsilon : ∀ j, j < p → geometry.epsilon j = G.epsilon j
  inner_joins : ∀ sign j u, j < p → (geometry.room sign j).start < u →
    (G.room sign j).start < u → (geometry.room sign j).good u = (G.room sign j).good u
  inner_rooms : ∀ sign j u, j < p → (geometry.room sign j).start < u →
    (G.room sign j).start < u →
      (geometry.room sign j).collarWidth u = (G.room sign j).collarWidth u ∧
        (geometry.room sign j).side u = (G.room sign j).side u
  coupled_subset : ∀ sign, coupledDomain geometry sign p ⊆ coupledDomain G sign p

/-- Every geometry is a narrowing of itself. -/
def AngularNarrowing.refl {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (p : Fin m) : AngularNarrowing G p where
  geometry := G
  domains := fun _ _ => subset_rfl
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  coupled_subset := fun _ => subset_rfl

/-- Holomorphic rates on the narrowed coupled domain, close to each piece's
actual current-background rates. Source: 03-separation.tex:321–433. -/
structure HolomorphicRateProxies {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (p : Fin m) (N : AngularNarrowing G p) where
  scale : Bool → Fin m → ℂ → ℂ
  logarithm : Bool → Fin m → ℂ → ℂ
  scale_holomorphic : ∀ sign l, p ≤ l →
    AnalyticOnNhd ℂ (scale sign l) (closure (coupledDomain N.geometry sign p))
  logarithm_holomorphic : ∀ sign l, p ≤ l →
    AnalyticOnNhd ℂ (logarithm sign l) (closure (coupledDomain N.geometry sign p))
  lifted_identity : ∀ sign l z, p ≤ l → z ∈ coupledDomain N.geometry sign p →
    Complex.exp (logarithm sign l z) = scale sign l z
  error : VanishingModulus
  approximation : ∀ sign l j z, p ≤ l → j ≤ p →
    z ∈ coupledDomain N.geometry sign p → z ∈ (N.geometry.room sign j).domain →
    ‖scale sign l z - (G.determination sign j).scale l z‖ ≤ error.value z.re
  previousLog : Bool → ℂ → ℂ
  previous_holomorphic : ∀ sign, 0 < p.val →
    AnalyticOnNhd ℂ (previousLog sign) (closure (coupledDomain N.geometry sign p))
  previous_approximation : ∀ sign (h : 0 < p.val) j z, j ≤ p →
    z ∈ coupledDomain N.geometry sign p → z ∈ (N.geometry.room sign j).domain →
    ‖previousLog sign z - (G.determination sign j).logarithm ⟨p.val - 1, by omega⟩ z‖ ≤
      error.value z.re

namespace HolomorphicRateProxies

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {p : Fin m} {N : AngularNarrowing G p}

def barrier (B : HolomorphicRateProxies G p N) (sign : Bool) (z : ℂ) : ℂ :=
  B.scale sign p z - (N.geometry.sideWeight : ℂ) *
    ∑ i ∈ Finset.univ.filter (p < ·), B.scale sign i z -
      B.scale sign p z / Complex.exp ((N.geometry.sidePower : ℂ) *
        Complex.log (B.logarithm sign p z))

end HolomorphicRateProxies

/-- A proxy side bounds the positive component containing the real ray. -/
structure ProxySide {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {G : AngularGeometry P} {p : Fin m} {N : AngularNarrowing G p}
    (B : HolomorphicRateProxies G p N) : Prop where
  defining : ∀ sign z, z ∈ closure (coupledDomain N.geometry sign p) →
    N.geometry.sideDefining sign p z = B.barrier sign z
  positive : ∀ sign z, z ∈ coupledDomain N.geometry sign p → 0 < (B.barrier sign z).re

end Hilbert16.Blueprint

