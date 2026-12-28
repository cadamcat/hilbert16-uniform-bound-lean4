import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Slice
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Cofinal ordinary slices of an actual later tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Along any selected test the good contour stays in the owning fringe.
Its ordinary independent inputs tend to the original ordinary base. -/
theorem ControlledPacketTests.good_ordinary_tends (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j : Fin m) :
    let T := A.test i
    let z := fun u => atHeight sign u ((T.geometry.room sign j).good u)
    (∀ᶠ u in atTop, z u ∈ (T.geometry.room sign j).fringe) ∧
      Tendsto (fun u : ℝ => T.ordinary.value (z u)) atTop (𝓝 (fun l => (b l : ℂ))) := by
  let T := A.test i
  let B := T.geometry.room sign j
  let z := fun u => atHeight sign u (B.good u)
  have real (u : ℝ) : (z u).re = u := by simp [z,atHeight]
  have height (u : ℝ) : signedHeight sign (z u) = B.good u := by cases sign <;> simp [z,atHeight,signedHeight,lateralSign]
  have fringe : ∀ᶠ u in atTop, z u ∈ B.fringe := by
    filter_upwards [eventually_gt_atTop B.start] with u hu
    have order := B.ordered u hu
    have positive := B.collar_positive u hu
    have side := B.side_positive u hu
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [real,height] <;> linarith
  refine ⟨fringe,?_⟩
  have domain : ∀ᶠ u in atTop, z u ∈ B.domain := fringe.mono fun _ h => h.1
  have small : Tendsto (fun u => |(z u).im|) atTop (𝓝 0) := by
    have upper : Tendsto (fun u : ℝ => T.geometry.constant / T.path.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (T.geometry.rate_diverges j)
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ upper
    filter_upwards [domain] with u hu
    simpa only [real] using T.geometry.angular_width sign j (z u) hu
  obtain ⟨K,drift⟩ := A.ordinary_room_drift
  have difference : Tendsto (fun u => T.ordinary.value (z u)-T.ordinary.value (u : ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using (tendsto_const_nhds (x := K)).mul small)
    filter_upwards [domain,small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hs
    have start : T.geometry.commonStart < u := by rw [← T.geometry.common_start sign j]; simpa only [real] using hu.1
    have cut : T.workingAnchor - R.backstep ≤ u := (T.cut_lt_of_commonStart_lt start).le
    have ordinary : (u : ℂ) ∈ T.ordinary.domain :=
      A.ordinary_forward_strip i u (by simpa using start) (by simpa using cut) (by simpa using T.ordinary.halfWidth_positive)
    have h := drift i sign j (z u) hu (by simpa only [real] using cut) hs.le
    rw [real,← T.ordinary.real_agreement u ordinary] at h
    exact h
  have sum := difference.add T.ordinary.return_to_germ
  simpa only [zero_add,sub_add_cancel] using sum

variable {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}
  {T : PacketTest F n b R} {E : PacketEvaluation C T}

/-- A requested root fringe contains representatives with ordinary
inputs in every neighborhood of their original base. The selected
history and all lift marks are the actual ones of the tail data. -/
theorem LaterTailData.root_near (D : LaterTailData C V) (old : PacketData C)
    (request : PacketRequest m n k b) (sign : Bool) (j : Fin m) (own : j.val+1 = start.val)
    (W : Set (ComplexSpace n)) (near : W ∈ 𝓝 (fun l => (b l : ℂ))) :
    ∃ (lift : Tag) (x : ComplexSpace (n+k)), (fun l => x (Fin.castAdd k l)) ∈ W ∧
      Nonempty (RepresentativeAt (V.raw sign ⟨start,0⟩) lift x) := by
  obtain ⟨targets⟩ := old.regime.targets_nonempty (D.plan request).working
  obtain ⟨_,history,read⟩ := D.availability.through_anchors request targets
  let h := history 0
  let S := D.availability.state h
  have requestEq : S.request = (D.plan request).working := (read 0).1
  let T := S.family.test ()
  let L := D.history_tail h ()
  let use : PacketDomainUse m := ⟨sign,⟨start,0⟩,none,j,.fringe⟩
  have uses : use ∈ S.request.domainUses := by
    rw [requestEq]
    exact D.root_fringe_use request sign j own
  have tail : IsLaterTailLabel start use.label := ⟨le_rfl,fun _ _ => rfl⟩
  have covered := L.domain_uses use uses rfl tail (Or.inr (Or.inl ⟨own,rfl⟩))
  let z := fun u => atHeight sign u ((T.geometry.room sign j).good u)
  have real (u : ℝ) : (z u).re = u := by simp [z,atHeight]
  obtain ⟨fringe,tends⟩ := S.family.good_ordinary_tends () sign j
  obtain ⟨u,hf,hr,hc,hw⟩ := (fringe.and (L.coverage_ready.and
    ((eventually_ge_atTop (T.workingAnchor-S.request.backstep)).and (tends.eventually near)))).exists
  have admitted : z u ∈ T.admittedRegion L.coverageThreshold sign j .fringe := by
    refine ⟨hf,?_⟩
    rw [PacketTest.InWindow,real]
    exact ⟨hc,hr⟩
  have rawDomain : z u ∈ L.domain sign ⟨start,0⟩ := covered admitted
  obtain ⟨rep⟩ := (L.raw sign ⟨start,0⟩).sample_representative rawDomain
  refine ⟨(L.raw sign ⟨start,0⟩).lift,T.input (z u),?_,⟨rep⟩⟩
  have projection : (fun l => T.input (z u) (Fin.castAdd k l)) = T.ordinary.value (z u) := by
    funext l
    exact Fin.append_left _ _ _
  rw [projection]
  change W (T.ordinary.value (z u))
  exact hw

#print axioms ControlledPacketTests.good_ordinary_tends
#print axioms LaterTailData.root_near

end Hilbert16.Blueprint
