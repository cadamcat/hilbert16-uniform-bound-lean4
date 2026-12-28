import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.CompositeStartError
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The records of a composite member split along the smaller member

Where the start of a smaller member reads the composite start through the
replay, each reference of the composite block is read in one of two ways: an
input of the old chart of the smaller block, read off the input of the smaller
member, or an input which the smaller block adds, read as that input of the
start of the smaller member. These hold along every regime of the final chart.
On a domain where they hold, the records of the composite member are a fixed
analytic function of the input of the smaller member plus a fixed linear map of
the records of the smaller member. Source: `05-elimination.tex:84–98,388–401,636–649,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The start of a smaller member reads the composite start through the replay,
on the inputs of the old chart of the smaller block and on the start. -/
def Retention.CompositeReads {X' J J₁ I' K D : Endpoint source}
    (q₂ : Retention X' J) (BD : Retention D I') (p : Retention J J₁) (out : Retention I' K)
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K) (y : Space (K.n + K.k)) : Prop :=
  q₂.project (p.project (J₁.inputAt K new y)) = X'.inputAt D laterD ((BD.compose out).project y) ∧
    p.project (J₁.inputAt K new y) = J.inputAt I' later₂ (out.project y)

/-- Each reference of the composite block is read off the input of the smaller
member at a fixed input of the old chart of the smaller block, or is a fixed
input which the smaller block adds. -/
theorem Retention.composite_coordinate_cases {X' J J₁ I' K D : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (passive₂ : q₂.Passive) (passiveB : BD.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n) (hk : J.k = I'.k)
    (freshEq : q₂.freshFree = BD.freshFree) (inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n))
    (c : Fin (J.n + J.k)) :
    (∃ x' : Fin (X'.n + X'.k), ∀ y : Space (K.n + K.k),
      Retention.CompositeReads q₂ BD p out later₂ laterD new y →
        p.project (J₁.inputAt K new y) c = X'.inputAt D laterD ((BD.compose out).project y) x') ∨
    (∃ c' : Fin (I'.n + I'.k), c' ∉ range BD.position ∧ ∀ y : Space (K.n + K.k),
      Retention.CompositeReads q₂ BD p out later₂ laterD new y →
        p.project (J₁.inputAt K new y) c = y (out.position c')) := by
  by_cases hc : c ∈ range q₂.position
  · obtain ⟨x', rfl⟩ := hc
    left
    refine ⟨x', fun y hy => ?_⟩
    have ey := congrFun hy.1 x'
    rw [q₂.project_eq] at ey
    change p.project (J₁.inputAt K new y) (q₂.position x') = _ at ey
    exact ey
  · right
    induction c using Fin.addCases with
    | left l =>
      have hl : l ∉ range q₂.ordinary := (Retention.position_ordinary_not_range l).mp hc
      have hlt : l.val < J.n - X'.n := (passive₂.ordinary_not_range l).mp hl
      have lI : l.val < I'.n := by omega
      let l' : Fin I'.n := ⟨l.val, lI⟩
      refine ⟨Fin.castAdd I'.k l', ?_, fun y hy => ?_⟩
      · rw [Retention.position_ordinary_not_range, passiveB.ordinary_not_range]
        change l.val < I'.n - D.n
        omega
      · rw [hy.2, inputs₂ _ l l' rfl hlt, out.project_eq]
        rfl
    | right j =>
      have hj : j ∉ range q₂.free := (Retention.position_free_not_range j).mp hc
      let j' : Fin I'.k := Fin.cast hk j
      refine ⟨Fin.natAdd I'.n j', ?_, fun y hy => ?_⟩
      · rw [Retention.position_free_not_range]
        rintro ⟨i, hi⟩
        have fresh : j.val ∈ q₂.freshFree := fun i h => hj ⟨i, Fin.ext h⟩
        rw [freshEq] at fresh
        exact fresh i (by rw [hi]; rfl)
      · rw [hy.2, Endpoint.inputAt_free_at later₂ _ j j' rfl, out.project_eq]
        rfl

/-- Along every regime of the final chart, the start of the smaller member reads
the composite start through the replay. -/
theorem Retention.composite_points_along {X' J J₁ I' K D E : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (mapsB : BD.AlongFree fun z => q₂.project (J.inputAt I' later₂ z) = X'.inputAt D laterD (BD.project z))
    (mapsA : out.AlongFree fun z => p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z))
    (matchOut : out.MatchesAlongFree) (through : BD.AdmitsThrough out)
    (C' : Segment D K E) (hitsC' : C'.Hits)
    (proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (BD.compose out).project z)
    (W : PacketRegimeWitness E.field.core) :
    ∀ᶠ a in atTop, Retention.CompositeReads q₂ BD p out later₂ laterD new (C'.atStart (W.point a)) := by
  have mapsAB := Retention.AlongFree.compose mapsB mapsA matchOut through
  have admY : ∀ x ∈ E.field.core.realDomain, (BD.compose out).FreeAdmitted (C'.atStart x) := by
    intro x hx
    have h : C'.retention.project (C'.atStart x) ∈ D.field.core.realDomain := hitsC'.inside hx
    rw [proj] at h
    exact ((D.field.core.real_domain_product _).mp h).2
  have both : ∀ z : Space (K.n + K.k),
      (p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z) ∧
        q₂.project (J.inputAt I' later₂ (out.project z)) = X'.inputAt D laterD (BD.project (out.project z))) →
      Retention.CompositeReads q₂ BD p out later₂ laterD new z := by
    rintro z ⟨hB, hA⟩
    refine ⟨?_, hB⟩
    rw [hB, hA, Retention.compose_project]
    rfl
  filter_upwards [mapsAB.on_earlier C'.earlier W] with a h
  exact both _ (h (admY _ (W.admissible a))).self_of_nhds

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a domain where the start of the smaller member reads the composite start
through the replay, the records of the composite member are a fixed analytic
function of the input of the smaller member plus a fixed linear map of the
records of the smaller member. -/
theorem Layout.composite_records_split {X₀ X' J J₁ I' K D E : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (passive₂ : q₂.Passive) (passiveB : BD.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n) (hk : J.k = I'.k)
    (freshEq : q₂.freshFree = BD.freshFree) (inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n))
    (S : Segment D K E) (hitsS : S.Hits)
    (proj : ∀ z : Space (K.n + K.k), S.retention.project z = (BD.compose out).project z)
    {e' r' : ℕ} (L' : Layout S e' r') {refsD : Fin r' ↪ Fin (I'.n + I'.k)}
    (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range BD.position)
    (recordsD : ∀ j, L'.records j = out.position (refsD j))
    {Cc : Segment X₀ J₁ E} {e r : ℕ} (M : Layout Cc e r) {refs : Fin r ↪ Fin (J.n + J.k)}
    (records : ∀ j, M.records j = p.position (refs j))
    (reads : ∀ x ∈ E.field.core.realDomain,
      Retention.CompositeReads q₂ BD p out later₂ laterD new (S.atStart x)) :
    ∃ (H : Space (D.n + D.k) → Space r) (Pm : Space r' →L[ℝ] Space r),
      (∀ x ∈ E.field.core.realDomain, DifferentiableAt ℝ H (S.input x)) ∧
      ∀ x ∈ E.field.core.realDomain, M.record x = H (S.input x) + Pm (L'.record x) := by
  classical
  have cases := fun j => Retention.composite_coordinate_cases later₂ laterD new passive₂ passiveB cnt₂ hk
    freshEq inputs₂ (p := p) (out := out) (refs j)
  let Aj : Fin r → Prop := fun j => ∃ x' : Fin (X'.n + X'.k), ∀ y : Space (K.n + K.k),
    Retention.CompositeReads q₂ BD p out later₂ laterD new y →
      p.project (J₁.inputAt K new y) (refs j) = X'.inputAt D laterD ((BD.compose out).project y) x'
  have hB : ∀ j, ¬ Aj j → ∃ c' : Fin (I'.n + I'.k), c' ∉ range BD.position ∧ ∀ y : Space (K.n + K.k),
      Retention.CompositeReads q₂ BD p out later₂ laterD new y →
        p.project (J₁.inputAt K new y) (refs j) = y (out.position c') :=
    fun j h => (cases j).resolve_left h
  let xA : ∀ j, Aj j → Fin (X'.n + X'.k) := fun j h => Classical.choose h
  let cB : ∀ j, ¬ Aj j → Fin (I'.n + I'.k) := fun j h => Classical.choose (hB j h)
  have cBspec : ∀ j (h : ¬ Aj j), cB j h ∉ range BD.position ∧ ∀ y : Space (K.n + K.k),
      Retention.CompositeReads q₂ BD p out later₂ laterD new y →
        p.project (J₁.inputAt K new y) (refs j) = y (out.position (cB j h)) :=
    fun j h => Classical.choose_spec (hB j h)
  let iB : ∀ j, ¬ Aj j → Fin r' := fun j h => Classical.choose ((refsB (cB j h)).mpr (cBspec j h).1)
  have iBspec : ∀ j (h : ¬ Aj j), refsD (iB j h) = cB j h :=
    fun j h => Classical.choose_spec ((refsB (cB j h)).mpr (cBspec j h).1)
  let H : Space (D.n + D.k) → Space r := fun d j =>
    if h : Aj j then X'.inputAt D laterD d (xA j h) else 0
  let Pm : Space r' →L[ℝ] Space r := ContinuousLinearMap.pi fun j =>
    if h : Aj j then 0 else ContinuousLinearMap.proj (iB j h)
  have record_eq : ∀ x j, M.record x j = p.project (J₁.inputAt K new (S.atStart x)) (refs j) := by
    intro x j
    rw [p.project_eq]
    change J₁.inputAt E (new.trans S.earlier) x (M.records j) =
      J₁.inputAt K new (K.inputAt E S.earlier x) (p.position (refs j))
    rw [Endpoint.inputAt_trans new S.earlier, records]
    rfl
  refine ⟨H, Pm, fun x hx => ?_, fun x hx => ?_⟩
  · have an : DifferentiableAt ℝ (X'.inputAt D laterD) (S.input x) :=
      (laterD.analytic_input _ (hitsS.inside hx)).differentiableAt
    refine differentiableAt_pi.mpr fun j => ?_
    by_cases h : Aj j
    · have eq : (fun d => H d j) = fun d => X'.inputAt D laterD d (xA j h) := funext fun d => dif_pos h
      rw [eq]
      exact differentiableAt_pi.mp an (xA j h)
    · have eq : (fun d => H d j) = fun _ => (0 : ℝ) := funext fun d => dif_neg h
      rw [eq]
      exact differentiableAt_const _
  · obtain hr := reads x hx
    funext j
    rw [Pi.add_apply, record_eq]
    by_cases h : Aj j
    · have pm : Pm (L'.record x) j = 0 := by
        simp only [Pm, ContinuousLinearMap.pi_apply, dif_pos h, ContinuousLinearMap.zero_apply]
      have hv : H (S.input x) j = X'.inputAt D laterD (S.input x) (xA j h) := dif_pos h
      rw [pm, add_zero, hv, Classical.choose_spec h _ hr]
      change X'.inputAt D laterD ((BD.compose out).project (S.atStart x)) (xA j h) =
        X'.inputAt D laterD (S.retention.project (S.atStart x)) (xA j h)
      rw [proj]
    · have pm : Pm (L'.record x) j = L'.record x (iB j h) := by
        simp only [Pm, ContinuousLinearMap.pi_apply, dif_neg h, ContinuousLinearMap.proj_apply]
      have hv : H (S.input x) j = 0 := dif_neg h
      rw [pm, hv, zero_add, (cBspec j h).2 _ hr]
      change S.atStart x (out.position (cB j h)) = S.atStart x (L'.records (iB j h))
      rw [recordsD, iBspec j h]

#print axioms Retention.composite_coordinate_cases
#print axioms Retention.composite_points_along
#print axioms Layout.composite_records_split

end Hilbert16.CleanRoom
