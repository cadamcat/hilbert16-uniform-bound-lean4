import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.EliminationCenters.PacketDomains
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.TerminalAtlas.InitialChartCore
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

end Hilbert16.Blueprint.Elimination
