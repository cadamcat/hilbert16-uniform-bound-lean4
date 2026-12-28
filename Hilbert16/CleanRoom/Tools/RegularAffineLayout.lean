import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.Retest.PrefixSupport
/-! # The square Jacobian of an affine and regular replacement

The inverse ordinary map keeps the lower coordinates and reads the
stored scalar as its last coordinate. Its differentiability at the
actual hits follows from the real analytic room of the stored scalar.
Source: `05-elimination.tex:184–201,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag Tag₁ Tag₂ : Type} {M K l d d₁ d₂ : ℕ} {G : FlagSignature M K}
  {c : Space (l+1)}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) c}
  {Z : Fin (d₁+1) → RealPacketField Tag₁ G (l+1) (Fin.append (0 : Space l) (0 : Space 1))}
  {W : Fin (d₂+1) → RealPacketField Tag₂ G (l+1) (Fin.append (0 : Space l) (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  {E : PacketRegimeWitness (W 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse is analytic locally because it uses the stored
normalized scalar on its actual preceding room. -/
theorem regularAffineJacobian (H : StageHistory source Y B)
    (H₁ : StageHistory source Z D) (H₂ : StageHistory source W E)
    (S : Segment H.endpoint H.endpoint H₁.endpoint)
    (R : Segment H₁.endpoint H₁.endpoint H₂.endpoint)
    (L : Space (l+1) ≃L[ℝ] Space (l+1)) (i : Fin (d₁+1))
    (plainS : S.Plain) (hitsS : S.Hits) (plainR : R.Plain) (hitsR : R.Hits)
    (affine : S.input = affinePacketInput K c 0 L)
    (stepsR : R.changes = [.regular (0 : Space l) (0 : Space 1) (0 : Space 1) (.base i)])
    (valueR : ∀ x ∈ H₂.endpoint.field.core.realDomain,
      (Z i).value (R.atStart x) = x (Fin.castAdd K (Fin.last l))) :
    let C := S.extend R
    let plain : C.Plain := plainS
    let N := Layout.plainOrdinary C plain rfl
    ∀ a, (fderiv ℝ (N.square a) (N.anchor a)).IsInvertible := by
  let C := S.extend R
  have plain : C.Plain := plainS
  have hits := hitsS.extend hitsR plainR
  let N := Layout.plainOrdinary C plain rfl
  change ∀ a, (fderiv ℝ (N.square a) (N.anchor a)).IsInvertible
  intro a
  let cut := H.endpoint.field.freeInput (B.point (C.index a))
  let invAffine (p : Space (l+1)) : Space ((l+1)+K) :=
    affinePacketInput K 0 c L.symm (Fin.append p cut)
  let back (p : Space (l+1)) : Space (l+1) :=
    Fin.snoc (fun j : Fin l => invAffine p (Fin.castAdd K j.castSucc)) ((Z i).value (invAffine p))
  have reopen (z : Space (l+1)) (hz : z ∈ N.domain a) :
      invAffine (N.square a z) = R.atStart (N.assemble a z) := by
    have read : N.square a z = H.endpoint.field.ordinaryInput (C.input (N.assemble a z)) := by
      rw [Layout.plainOrdinary_square C plain rfl hits a z,
        Layout.plainOrdinary_assemble C plain rfl hits a z]
    have free (j : Fin K) : H.endpoint.field.freeInput (C.input (N.assemble a z)) j = cut j := by
      have hx : N.assemble a z ∈ H₂.endpoint.field.core.realDomain := hz
      rw [hits.explicit _ hx, plain.oldFree, Layout.plainOrdinary_assemble C plain rfl hits a z]
      change Fin.append (fun j₀ => z j₀) (H₂.endpoint.field.freeInput (E.point a))
        (Fin.natAdd (l+1) j) = B.point (C.index a) (Fin.natAdd (l+1) j)
      rw [Fin.append_right]
      change E.point a (Fin.natAdd (l+1) j) = B.point (C.index a) (Fin.natAdd (l+1) j)
      have exactAnchor := congrFun (hits.exact_hit a) (Fin.natAdd (l+1) j)
      have freeAnchor := hits.explicit _ (E.admissible a) j
      rw [plain.oldFree,Fin.cast_eq_self] at freeAnchor
      change C.input (E.point a) (Fin.natAdd (l+1) j) = E.point a (Fin.natAdd (l+1) j) at freeAnchor
      exact freeAnchor.symm.trans exactAnchor
    have assembled : Fin.append (N.square a z) cut = C.input (N.assemble a z) := by
      funext j
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, read]; rfl
      | right j => rw [Fin.append_right]; exact (free j).symm
    unfold invAffine
    rw [assembled, Segment.extend_input, Function.comp_apply, affine]
    exact affinePacketInput_inverse (k := K) 0 c L.symm _
  have inverse (z : Space (l+1)) (hz : z ∈ N.domain a) : back (N.square a z) = z := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · unfold back
      rw [Fin.snoc_last, reopen z hz, valueR _ hz,
        Layout.plainOrdinary_assemble C plain rfl hits a z]
      erw [Fin.append_left]
      try rfl
    · unfold back
      rw [Fin.snoc_castSucc, reopen z hz]
      have keep : Change.preserves R.changes
          (InputPlace.ofIndex (Fin.castAdd K j.castSucc))
          (InputPlace.ofIndex (Fin.castAdd K j.castSucc)) := by
        simp [stepsR, Change.preserves, Change.shape, follows_single, Shape.keeps, InputPlace.retained,j.isLt]
      rw [R.read_retained (i := Fin.castAdd K j.castSucc) (j := Fin.castAdd K j.castSucc) keep,
        Layout.plainOrdinary_assemble C plain rfl hits a z]
      erw [Fin.append_left]
      try rfl
  let z₀ := N.anchor a
  have inside : z₀ ∈ N.domain a := by
    change N.assemble a z₀ ∈ H₂.endpoint.field.core.realDomain
    rw [N.assemble_anchor hits a]
    exact E.admissible a
  have hitInside : invAffine (N.square a z₀) ∈ (Z i).core.realDomain := by
    rw [reopen z₀ inside, H₁.slot_domain i]
    exact R.earlier.inside _ inside
  have appendDiff : DifferentiableAt ℝ (fun p : Space (l+1) => Fin.append p cut) (N.square a z₀) := by
    apply differentiableAt_pi.mpr
    intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact differentiableAt_apply j _
    | right j =>
      simpa only [Fin.append_right] using (differentiableAt_const (c := cut j) :
        DifferentiableAt ℝ (fun _ : Space (l+1) => cut j) (N.square a z₀))
  have invDiff : DifferentiableAt ℝ invAffine (N.square a z₀) :=
    (affinePacketInput_analytic 0 c L.symm _ (mem_univ _)).differentiableAt.comp _ appendDiff
  have backDiff : DifferentiableAt ℝ back (N.square a z₀) := by
    apply differentiableAt_pi.mpr
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [back,Fin.snoc_last]
      exact ((Z i).analytic _ hitInside).differentiableAt.comp _ invDiff
    · simp only [back,Fin.snoc_castSucc]
      have coord : DifferentiableAt ℝ (fun x : Space ((l+1)+K) => x (Fin.castAdd K j.castSucc))
          (invAffine (N.square a z₀)) := differentiableAt_apply _ _
      exact coord.comp _ invDiff
  apply Layout.invertible_of_local_inverse (N.square_differentiable inside) backDiff
  filter_upwards [(N.domain_open a).mem_nhds inside] with z hz
  exact inverse z hz

#print axioms regularAffineJacobian

end Hilbert16.CleanRoom.StageHistory
