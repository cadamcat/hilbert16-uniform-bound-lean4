import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparePlaced
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.Retest.PrefixSupport
/-! # The initial slot comparisons at the transported hit

Read the stored reverse Taylor polynomials on the actual lifted chart.
Setting the transverse coordinate to zero gives the base slots and
current monomials of the section. The comparison therefore starts
exactly at the projected image of the completed center hit.
Source: `05-elimination.tex:233–245,264–281,307–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n k' r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J D W : Endpoint source}

theorem exponent_nonnegative_cast {m m' : ℕ} (hm : m = m') (γ : Space m)
    (h : 0 ≤ exponentOfCoordinates m γ) :
    0 ≤ exponentOfCoordinates m' (fun j => γ (Fin.cast hm.symm j)) := by
  subst hm
  exact h

theorem slotsTrack_of_reverse_list (calculus : Packages.FormulaPacketClosure source)
    (sec : SectionOf I J) (h : I.Earlier W) {extra : ℕ} (p : CommonInputs J W extra) (proj : CommonInputs J I 1)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : ∀ x, proj.project (I.inputAt W h x) = p.project x)
    (old : J.Earlier D) {time : ℕ → ℕ} (ht : Tendsto time atTop atTop)
    (aligned : ∀ i, p.project (W.anchors.point i) = J.inputAt D old (D.anchors.point (time i)))
    (hm : I.m = J.m) {γ : Fin r → Space I.m} (nonneg : ∀ t, 0 ≤ exponentOfCoordinates I.m (γ t))
    {w : Fin I.n} (hw : w.val = J.n) {depth : ℕ} (stored : h.ReverseList w depth γ)
    {ρ : ℕ → ℝ} {pw : ℕ} (hpower : 1 ≤ pw) (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (free : Fin k' → Fin W.k)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice free W.anchors.point) W.field.core.realDomain)
    (sectionRoom : RoomIn W.anchors.point ρ pw (frozenSlice free W.anchors.point)
      (p.project ⁻¹' J.field.core.realDomain))
    (budget cost : ℕ) (hc : 1 ≤ cost) (hd : budget + 1 < depth)
    (accuracy : cost * budget + (budget + 1) ≤ depth)
    (transverse : ∃ C : ℝ, ∀ᶠ i in atTop,
      |I.inputAt W h (W.anchors.point i) (Fin.castAdd I.k w)| ^ cost ≤ C * ρ i) :
    SlotsTrack J.slots J.anchors W.slots W.anchors p.ordinary (Fin.cast p.free.symm) free ρ
      (J.indexAt D old ∘ time) pw budget (fun t j => γ t (Fin.cast hm.symm j)) := by
  have center : I.b w = 0 :=
    (Fin.heq_fun_iff sec.1).mp (Endpoint.restrict_base sec.2.2.2.1 sec.2.2.2.2).1 w
  have opened : IsOpen (p.project ⁻¹' J.field.core.realDomain) := by
    rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
    exact J.field.core.realDomain_open.preimage (ContinuousLinearMap.continuous _)
  have nonnegρ := unit.mono (fun _ hi => hi.1.le)
  refine slotsTrack_of_placement p (calculus.1 J).1 old ht aligned lim unit
    (fun j => Fin.cast p.free (free j)) free (fun j => by simp)
    room sectionRoom budget _ (fun t => exponent_nonnegative_cast hm (γ t) (nonneg t)) ?_ ?_
  · intro l
    let s := Fin.cast (congrArg Nat.succ sec.2.2.1.symm) l
    obtain ⟨j, near⟩ := (stored.1 s).stores.reverse_near rfl (I.history.positive s) center
      (budget + 1) budget cost hc (Nat.succ_pos _) hd accuracy hpower lim unit free room transverse
    refine ⟨j, NearIn.of_room near sectionRoom opened (fun _ _ _ => rfl) ?_ nonnegρ⟩
    intro i x hx
    have mem : proj.project (I.inputAt W h x) ∈ J.field.core.realDomain := by
      rw [inputs x]
      exact hx
    dsimp only
    rw [← inputs x]
    exact (sec.slot_project proj lower (Fin.castAdd I.k w) hw s l rfl _ mem).symm
  · intro t
    obtain ⟨ok, _, _⟩ := (calculus.1 I).1 (.monomial (γ t)) trivial
    have pos : ((I.history.packet (.monomial (γ t))).get ok).Positive :=
      (I.history.formula_bounded (.monomial (γ t)) trivial ok fun γ' hγ => by
        rw [show γ' = γ t from hγ]
        exact monomial_boundedNear I.field I.anchors (γ t) (nonneg t)).2
    obtain ⟨j, near⟩ := (stored.2.1 t).stores.reverse_near ok pos center
      (budget + 1) budget cost hc (Nat.succ_pos _) hd accuracy hpower lim unit free room transverse
    refine ⟨j, NearIn.of_room near sectionRoom opened (fun _ _ _ => rfl) ?_ nonnegρ⟩
    intro i x hx
    have mem : proj.project (I.inputAt W h x) ∈ J.field.core.realDomain := by
      rw [inputs x]
      exact hx
    dsimp only
    rw [← inputs x]
    exact (sec.monomial_project proj lower (Fin.castAdd I.k w) hw hm (γ t) _ mem).symm

#print axioms slotsTrack_of_reverse_list

end Hilbert16.CleanRoom
