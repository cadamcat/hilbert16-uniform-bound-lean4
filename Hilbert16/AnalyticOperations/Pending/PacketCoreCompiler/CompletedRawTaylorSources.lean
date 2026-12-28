import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.LiftedRoom
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Lifted sources for completed raw Taylor coefficient formulas -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- A finite Taylor coefficient of the actual input raw functions at one
prefix, with its original representatives and argument-domain cut. -/
def completedRawTaylorSource (H : RegularPacketOperation A B) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) : LiftedFunction Tag (n + k) where
  Representative := CompletedRawTaylorRepresentative A sign d μ
  tag := fun R => R.base.lift
  domain := fun R => R.domain H.domain
  domain_open := fun R => R.domain_open H.domain
  value := fun R => R.value H.value
  smooth := fun R => R.smooth H.domain H.value H.analytic
  overlap := fun R S h => R.overlap S h H.domain H.value

/-- Independence is inherited from the original raws at the same depth,
including every completed raw factor and the zero-prefix base tuple. -/
theorem completedRawTaylorSource_independent (H : RegularPacketOperation A B) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) :
    (completedRawTaylorSource H sign d μ).IndependentBefore (fun l => (F.freeNode l).val) d.val := by
  classical
  intro R x y hx hy hord hfree
  have hR := (R.mem_domain H.domain x).mp hx
  have hS := (R.mem_domain H.domain y).mp hy
  have htuple : R.base.tuple x = R.base.tuple y := by
    funext i
    exact (A.core i).raw_independent sign ⟨d, 0⟩ (R.base.input i) x y
      (mem_iInter.mp (interior_subset hR.1).1 i)
      (mem_iInter.mp (interior_subset hS.1).1 i) hord hfree
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg₂ (· * ·)
  · exact congrArg (fun z => (1 / (p.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn p.2.val) H.value z) htuple
  · apply Finset.prod_congr rfl
    intro q _
    exact (A.core (p.2.val q)).raw_independent sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩
      (R.factor p q) x y (hR.2 p q) (hS.2 p q) hord hfree

/-- Original point samples construct a representative of the finite
Taylor source at the same point and determination. -/
def completedRawTaylorSourceAt (H : RegularPacketOperation A B) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (lift : Tag) (x : ComplexSpace (n + k))
    (base : ∀ i, RepresentativeAt ((A.core i).raw sign ⟨d, 0⟩) lift x)
    (factor : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      RepresentativeAt ((A.core (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) lift x)
    (harg : (fun i => (base i).value) ∈ H.domain) :
    RepresentativeAt (completedRawTaylorSource H sign d μ) lift x := by
  let baseRep : AnalyticLiftedRepresentative (fun i => (A.core i).raw sign ⟨d, 0⟩) :=
    { lift := lift
      input := fun i => (base i).representative
      same_lift := fun i => (base i).same_lift }
  let R : CompletedRawTaylorRepresentative A sign d μ :=
    { base := baseRep
      factor := fun p q => (factor p q).representative
      factor_lift := fun p q => (factor p q).same_lift }
  refine ⟨R, (R.mem_domain H.domain x).mpr ⟨?_, fun p q => (factor p q).contains⟩, rfl⟩
  change x ∈ baseRep.room H.domain
  rw [baseRep.room_eq H.domain H.domain_open]
  exact ⟨mem_iInter.mpr (fun i => (base i).contains), harg⟩

/-- The selected representative evaluates precisely the finite colored
Taylor formula on the supplied actual input samples. -/
theorem completedRawTaylorSourceAt_value (H : RegularPacketOperation A B) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (lift : Tag) (x : ComplexSpace (n + k))
    (base : ∀ i, RepresentativeAt ((A.core i).raw sign ⟨d, 0⟩) lift x)
    (factor : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      RepresentativeAt ((A.core (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) lift x)
    (harg : (fun i => (base i).value) ∈ H.domain) :
    (completedRawTaylorSourceAt H sign d μ lift x base factor harg).value =
      ∑ p : CompletedPrefixTaylorIndex A sign d μ,
        (1 / (p.1.val.length.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn p.2.val) H.value (fun i => (base i).value) *
          ∏ q : Fin p.1.val.length, (factor p q).value := rfl

/-- Every admitted source sample exposes the actual zero-prefix input
tuple, at the same determination, inside the operation's domain. -/
theorem completedRawTaylorSource_argument (H : RegularPacketOperation A B) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val)
    (R : (completedRawTaylorSource H sign d μ).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (completedRawTaylorSource H sign d μ).domain R) :
    ∃ base : ∀ i, RepresentativeAt ((A.core i).raw sign ⟨d, 0⟩)
        ((completedRawTaylorSource H sign d μ).tag R) x,
      (fun i => (base i).value) ∈ H.domain := by
  have h := interior_subset ((R.mem_domain H.domain x).mp hx).1
  exact ⟨fun i => ⟨R.base.input i, mem_iInter.mp h.1 i, R.base.same_lift i⟩, h.2⟩

/-- Outside the completed positive raw semigroup the colored word fiber is
empty, so the fixed finite Taylor function is literally zero. -/
theorem completedRawTaylorSource_outside_closure (H : RegularPacketOperation A B) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val)
    (hμ : exponentOfCoordinates d.val μ ∉
      AddSubmonoid.closure (completedPositivePrefixSupport A sign d))
    (R : (completedRawTaylorSource H sign d μ).Representative) (x : ComplexSpace (n + k)) :
    (completedRawTaylorSource H sign d μ).value R x = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  exact (hμ (completedPrefixTaylorIndex_mem_closure A sign d μ p)).elim

end Hilbert16.AnalyticOperations
