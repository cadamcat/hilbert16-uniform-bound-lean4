import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The common lifts of the analytic tuple at the center and on each band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.AnalyticOperations

/-- At the center and at zero prefixes use the actual values
of the analytic operation. Its room keeps every argument's
domain and its own argument constraint.
Source: `04-calculus.tex:95–109,197–209,623–652`. -/
def analyticCentral (adm : Stage.wellFormed Y B (.analytic s f U fs)) : LiftedFunction Tag (N+K) :=
  analyticLifted (fun i => (H.argument ok i).core.central) U f (analytic_function adm)

def zeroRaw (adm : Stage.wellFormed Y B (.analytic s f U fs)) (sign : Bool)
    (α : PacketLabel M) : LiftedFunction Tag (N+K) :=
  analyticLifted (fun i => (H.argument ok i).core.raw sign α) U f (analytic_function adm)

theorem central_holomorphic (r : (H.analyticCentral ok adm).Representative) :
    AnalyticOnNhd ℂ ((H.analyticCentral ok adm).value r)
      ((H.analyticCentral ok adm).domain r) :=
  analyticLifted_holomorphic _ _ _ (analytic_function adm)
    (fun i => (H.argument ok i).core.central_holomorphic) r

theorem zeroRaw_independent (sign : Bool) (α : PacketLabel M) :
    (H.zeroRaw ok adm sign α).IndependentBefore (fun i => (G.freeNode i).val) α.1.val := by
  intro r x y hx hy ordinary free
  apply congrArg f
  funext i
  exact (H.argument ok i).core.raw_independent sign α (r.input i) x y
    (mem_iInter.mp (interior_subset hx).1 i) (mem_iInter.mp (interior_subset hy).1 i)
    ordinary free

theorem root_coverage (sign : Bool) (r : (H.zeroRaw ok adm sign (PacketLabel.root M)).Representative)
    (x : ComplexSpace (N+K)) (hx : x ∈ (H.zeroRaw ok adm sign (PacketLabel.root M)).domain r) :
    Nonempty (RepresentativeAt (H.analyticCentral ok adm) r.lift x) := by
  let Z := fun i => (H.argument ok i).core
  have reps (i) : Nonempty (RepresentativeAt (Z i).central r.lift x) := by
    obtain ⟨v⟩ := (Z i).root_coverage sign (r.input i) x (mem_iInter.mp (interior_subset hx).1 i)
    exact ⟨⟨v.representative,v.contains,v.same_lift.trans (r.same_lift i)⟩⟩
  let c := fun i => Classical.choice (reps i)
  have eq : (fun i => (c i).value) = r.tuple x := by
    funext i
    exact ((Z i).root_identity sign r.lift x
      ⟨r.input i,mem_iInter.mp (interior_subset hx).1 i,r.same_lift i⟩ (c i)).symm
  have valid : (fun i => (c i).value) ∈ U := by
    rw [eq]
    exact (interior_subset hx).2
  exact ⟨analyticLiftedAt _ _ (analytic_open adm) _ (analytic_function adm) _ x c valid⟩

theorem root_identity (sign : Bool) (u : Tag) (x : ComplexSpace (N+K))
    (r : RepresentativeAt (H.zeroRaw ok adm sign (PacketLabel.root M)) u x)
    (v : RepresentativeAt (H.analyticCentral ok adm) u x) : r.value = v.value := by
  apply congrArg f
  funext i
  exact (H.argument ok i).core.root_identity sign u x
    ⟨r.representative.input i,mem_iInter.mp (interior_subset r.contains).1 i,
      (r.representative.same_lift i).trans r.same_lift⟩
    ⟨v.representative.input i,mem_iInter.mp (interior_subset v.contains).1 i,
      (v.representative.same_lift i).trans v.same_lift⟩

#print axioms analyticCentral
#print axioms central_holomorphic
#print axioms zeroRaw_independent
#print axioms root_coverage
#print axioms root_identity

end Hilbert16.CleanRoom.RawStack
