import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledGrowthInventory
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixGrowth
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.Retest.PrefixSupport
/-! # The selected exponents of all derivative estimates at a solved label

The finite inventory is chosen once at a label. All derivative
orders and all defects on its sheet are then estimated at those
same exponents. At any earlier depth there are finitely many
projected exponents over each fixed prefix of the label.
Source: `04-calculus.tex:59–71,95–127,943–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (clean : Bool) {c : ℝ} (c0 : 0 < c) (sign : Bool) (x : PacketLabel m)

def growthExponents : Finset (OldItem m q) :=
  let hm := (Nat.zero_le _).trans_lt S.context.firstBand.isLt
  let items := (series_growth_inventory symbols A clean sign x.1 hm c0).choose
  PrefixBudget.raws q hm (fun r => items r (cut r (ofPrefix x.1 x.2)))

theorem growthExponents_project (p : Fin (m + 1)) (r : ℕ) (positive : 0 < r) (γ : FlagExponent m) :
    ∃ B : Finset (FlagExponent m), ∀ α, cut r (ofPrefix p α) = γ →
      ∀ o ∈ growthExponents symbols A clean c0 sign ⟨p, α⟩,
        ∃ s ν, o = OldItem.raw s ν ∧ cut r ν ∈ B := by
  classical
  let hm := (Nat.zero_le _).trans_lt S.context.firstBand.isLt
  let items := (series_growth_inventory symbols A clean sign p hm c0).choose
  refine ⟨insert 0 (items r γ), fun α eq o ho => ?_⟩
  obtain ⟨s, ν, rfl, h⟩ := PrefixBudget.raw_cases (hm := hm) ho
  refine ⟨s, ν, rfl, ?_⟩
  rcases h with rfl | admitted
  · rw [cut_zero]
    exact Finset.mem_insert_self _ _
  · subst γ
    exact Finset.mem_insert_of_mem (admitted r positive)

theorem growthExponents_bounds :
    let f := seriesValue symbols A clean sign x.1 x.2
    let t := growthExponents symbols A clean c0 sign x
    ∀ N, ∃ N', ∀ z : SheetPoint symbols A sign x.1, z.Exact c → z.Good clean t N' →
      SmoothAt (fun y => f z.read (z.sheet y)) z.point ∧ ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y => f z.read (z.sheet y)) z.point‖ ≤ Real.exp z.scale ∧
          ∀ i, ‖complexIndependentJet w (wirtBar i fun y => f z.read (z.sheet y)) z.point‖ ≤ z.mass * Real.exp z.scale := by
  intro f t
  let hm := (Nat.zero_le _).trans_lt S.context.firstBand.isLt
  have hf : f ∈ SheetPoint.fixedRing clean symbols A sign x.1 c t :=
    (series_growth_inventory symbols A clean sign x.1 hm c0).choose_spec x.2
  have tame : TameMap (fun _ : Unit => SheetPoint.goodFilter clean symbols A sign x.1 c t)
      SheetPoint.scale SheetPoint.point SheetPoint.sheet :=
    ⟨(SheetPoint.eventually_good clean c t 0).mono fun _ hz => hz.1.smooth,
      fun l s N => SheetPoint.good_order (fun z a _ => (a.smooth l).slotD s)
        (fun z _ _ g w hw => g.sheet l s w hw) N⟩
  obtain ⟨_, bounds⟩ := exists_sheet_bounds_at clean c0 (fun _ : Unit => t)
    (SheetPoint.fixedStages clean c t) tame
    (fun r => SheetPoint.fixedRing_equation clean r ((PrefixBudget.raw_mem (hm := hm)).mpr (Or.inl rfl)))
    (f := f) hf
  exact bounds

#print axioms growthExponents_project
#print axioms growthExponents_bounds

end Hilbert16.CleanRoom.Series
