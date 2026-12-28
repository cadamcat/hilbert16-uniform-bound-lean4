import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTransition
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRaw
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Growth on a finite list of projected old exponents

Choose the old exponents for all derivative orders at once. The
calculation uses the bounded functions on precisely that stage of the
old estimates. The equations at zero supply the Jacobian inverse
and the defects of the graph.
Source: `04-calculus.tex:59–71,95–127,943–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)}
  (clean : Bool) {sign : Bool} {p : Fin (m + 1)} {c : ℝ}

namespace SheetPoint

theorem fixedStages (c : ℝ) (t : Finset (OldItem m q)) :
    Stages (fun _ : Unit => goodFilter clean symbols A sign p c t) SheetPoint.scale :=
  ⟨fun _ _ _ => le_rfl, (good_stages c).large t⟩

def fixedRing (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
    (sign : Bool) (p : Fin (m + 1)) (c : ℝ) (t : Finset (OldItem m q)) :
    Subring (Readings (sourceAtlas symbols A) sign p) :=
  (boundedRing (fixedStages clean c t) SheetPoint.mass fun z : SheetPoint symbols A sign p =>
    z.sheet z.point).comap (along SheetPoint.read)

variable {t : Finset (OldItem m q)}

theorem fixedRing_value {s : Source m q} (hs : Source.At p.val s) {ν : FlagExponent m}
    (hν : ν ∈ readLabels symbols A clean sign s p.val) (own : OldItem.raw s ν ∈ t) :
    Reading.value s (prefixOf p ν) ∈ fixedRing clean symbols A sign p c t := by
  refine ⟨⟨(), good_order (fun z _ g => g.smooth s ν own hs hν) fun z N _ g w hw => g.raw s ν own hs hν w hw⟩,
    fun l => ⟨(), good_order (fun z _ g => contDiffAt_const.mul ((g.smooth s ν own hs hν).wirtBar l))
      fun z N a g w hw => ?_⟩⟩
  have move := (jet_const_mul ((g.smooth s ν own hs hν).wirtBar l) ((z.mass : ℂ))⁻¹ w).self_of_nhds
  refine (congrArg norm move).trans_le ?_
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg a.mass_pos.le, inv_mul_le_iff₀ a.mass_pos]
  exact g.defect s ν own hs hν l w hw

theorem fixedRing_equation (r : Fin q) (here : OldItem.raw (.equation r) 0 ∈ t) :
    ((openRules symbols A sign p).equation r).coeff 0 ∈ fixedRing clean symbols A sign p c t := by
  have active : (0 : FlagExponent m) ∈ readLabels symbols A clean sign (.equation r) p.val :=
    ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
  change (rawArray (sourceAtlas symbols A) sign p (.equation r) (nonnegExponents m)).coeff 0 ∈ _
  rw [rawArray_of_mem (At := sourceAtlas symbols A) (sign := sign) (p := p) (ν := 0) (s := .equation r) (L := nonnegExponents m) active]
  exact fixedRing_value clean (s := .equation r) (p := p) trivial active here

theorem fixedRing_reciprocal (c0 : 0 < c) (zero : ∀ r, OldItem.raw (.equation r) 0 ∈ t) :
    (fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign p) ∈
      fixedRing clean symbols A sign p c t := by
  have jac : zeroJacobian symbols A sign p ∈ fixedRing clean symbols A sign p c t :=
    det_mem _ fun r l => Bounded.wirt (fixedStages clean c t) (fixedRing_equation clean r (zero r))
      (unknownCoordinate n k l)
  exact Bounded.inv (fixedStages clean c t) jac c0 ((eventually_good clean c t 0).mono fun _ hz => hz.1.regular)

end SheetPoint

#print axioms SheetPoint.fixedRing_value
#print axioms SheetPoint.fixedRing_reciprocal

end Hilbert16.CleanRoom.Series
