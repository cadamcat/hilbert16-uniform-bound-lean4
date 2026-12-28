import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestedProjectedRoom
/-! # A product cut over the admitted retained inputs

The exact retest comparisons need the old free room. Intersecting
only the free side of the final product with its preimage preserves
the late anchors and every power room already in both domains.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:495–526,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}

/-- The selected common product keeps the exact retest comparison
everywhere. Its radius is relative to the original and the retested
admitted domains. -/
theorem AlongFree.admitted_product {test : Space (D.n+D.k) → Prop}
    (ok : p.AlongFree test) (same : p.SameStage s) :
    ∃ (N : ℕ) (U : Set (Space D.n)) (V : Set (Space D.k)) (cut : Stage.cuttable D.slots U V),
      (∀ a, D.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, p.FreeAdmitted x ∧ test x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in atTop, ∀ x ∈ D.field.core.realDomain,
        dist x (D.anchors.point a) < δ → p.FreeAdmitted x → x ∈ productSet U V := by
  have atPoint (W : PacketRegimeWitness D.field.core) :
      ∀ᶠ a in atTop, p.FreeAdmitted (W.point a) → test (W.point a) :=
    (ok W).mono fun _ h hfree => (h hfree).self_of_nhds
  obtain ⟨N,U,V,cut,points,holds,δ,pos,around⟩ :=
    D.cofinal_product_room_fixed (fun x => p.FreeAdmitted x → test x) atPoint
  let freeProjection (y : Space D.k) : Space E.k := y ∘ p.free
  have continuous_free : Continuous freeProjection := continuous_pi fun j => continuous_apply (p.free j)
  have realFree (x : Space (D.n+D.k)) : p.FreeAdmitted x ↔
      freeProjection (D.field.freeInput x) ∈ E.field.core.freeDomain := by
    change E.field.freeInput (p.project x) ∈ E.field.core.freeDomain ↔ _
    rw [show E.field.freeInput (p.project x) = freeProjection (D.field.freeInput x) from by
      funext j
      simp only [RealPacketField.freeInput, Retention.project, Fin.append_right,
        freeProjection, Function.comp_apply]]
  let V' := V ∩ freeProjection ⁻¹' E.field.core.freeDomain
  have oldInside : Inside D.field.core U V := cut.choose 0
  have inside : Inside D.field.core U V' :=
    ⟨oldInside.1,oldInside.2.1,oldInside.2.2.1.inter (E.field.core.freeDomain_open.preimage continuous_free),
      fun x hx => oldInside.2.2.2 ⟨hx.1,hx.2.1⟩⟩
  have selected : ∀ᶠ a in atTop, p.FreeAdmitted (D.anchors.point a) := by
    filter_upwards [same.2.1] with a ha
    unfold FreeAdmitted
    rw [ha]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible (s a))).2
  obtain ⟨N₁,tail⟩ := eventually_atTop.mp selected
  let N' := N+N₁
  have ref (a : ℕ) : D.anchors.point (a+N') ∈ productSet U V' := by
    have read := points (a+N₁)
    have shift : a+N' = (a+N₁)+N := by dsimp [N']; omega
    rw [← shift] at read
    exact ⟨read.1,read.2,(realFree _).mp (tail _ (by dsimp [N']; omega))⟩
  let strict : StrictMono (fun a : ℕ => a+N') := fun _ _ hab => Nat.add_lt_add_right hab _
  let chart := D.selectAnchors (fun a => a+N') strict
  have cut' : Stage.cuttable D.slots U V' := chart.history.restrictions U V' inside ref
  refine ⟨N',U,V',cut',ref,?_,δ,pos,?_⟩
  · intro x hx
    have admitted := (realFree x).mpr hx.2.2
    exact ⟨admitted,holds x ⟨hx.1,hx.2.1⟩ admitted⟩
  · filter_upwards [around] with a ready x hx near admitted
    have read := ready x hx near
    exact ⟨read.1,read.2,(realFree x).mp admitted⟩

#print axioms AlongFree.admitted_product

end Hilbert16.CleanRoom.Retention
