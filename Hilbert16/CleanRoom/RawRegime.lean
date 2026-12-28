import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The real anchors of a raw library under a change of ordinary variables -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {Y : Fin (d+1) → RealPacketField T F n b}
  {M : Move b c} (ok : M.RawPull Y) (B : PacketRegimeWitness (Y 0).core)

/-- Read the background of the selected contextual scalar
at its actual determination. The signs of the other operands
do not affect this identity. Source: `04-calculus.tex:95–109,141–158`. -/
theorem RawPull.background (x : Space (l+k)) (hx : x ∈ (M.rawSlots Y ok 0).core.realDomain)
    (i : Fin m) : (M.rawSlots Y ok 0).core.realBackgroundFunction x i =
      (Y 0).core.realBackgroundFunction (M.input k x) i := by
  let Z := (M.rawSlots Y ok 0).core
  have inside := (M.raw_value Y ok 0 hx).1
  have step := ok.pulls M Y 0
  have same : (Y 0).core.firstBand = Z.firstBand :=
    Fin.ext ((Y 0).core.firstBand_zero.trans Z.firstBand_zero.symm)
  have pull : Stage.localPullback (M.complexInput k)
      ((Y 0).core.background true (Y 0).core.firstBand i)
      (Z.background true Z.firstBand i) := by
    rw [same,(Y 0).core.background_raw_identity,Z.background_raw_identity]
    exact step.2.2.2.2.2.2.2.2.1 i true _
  have compatible : Z.realLift x = (Y 0).core.realLift (M.input k x) :=
    congrFun step.2.2.2.1 x
  have value := pull.value ((Y 0).core.realBackground _ inside i)
    (Z.realBackground x hx i) (M.real_input x) compatible
  apply Complex.ofReal_injective
  exact (Z.realBackground_identity x hx i).symm.trans
    (value.trans ((Y 0).core.realBackground_identity _ inside i))

theorem RawPull.at_hits (x : ℕ → Space (l + k))
    (hit : ∀ a, M.input k (x a) = B.point a)
    (ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 c)) :
    RegimeAt (M.rawSlots Y ok 0).core x := by
  have step := ok.pulls M Y 0
  have inside (a) : x a ∈ (M.rawSlots Y ok 0).core.realDomain :=
    (step.2.1 _).mpr ((hit a).symm ▸ B.admissible a)
  refine ⟨⟨x,inside,ord,B.flag,B.flag_saturated,?_,?_⟩,rfl⟩
  · intro a i
    rw [← (M.rawSlots Y ok 0).core.realScale_identity]
    have eq : (M.rawSlots Y ok 0).core.realScaleFunction (x a) = (Y 0).scale (B.point a) :=
      (step.2.2.1 _ (inside a)).2.trans (congrArg (Y 0).scale (hit a))
    rw [eq,RealPacketField.scale,dite_eq_left (B.admissible a)]
    exact B.flag_scale _ _
  · intro a i
    rw [(M.rawSlots Y ok 0).core.realBackground_identity,Complex.ofReal_re,
      ok.background _ (inside a),hit]
    have h := B.flag_background a i
    rw [(Y 0).core.realBackground_identity,Complex.ofReal_re] at h
    exact h

/-- An affine change or passive extension keeps the entire
selected sequence. At a section it suffices to retain the
free inputs and a subsequence.
Source: `04-calculus.tex:223–241,1068–1105,1121–1133`. -/
theorem RawPull.selected_regime :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt (M.rawSlots Y ok 0).core
      (M.sample k (B.point ∘ s)) := by
  cases M with
  | affine b c L =>
    refine ⟨id,strictMono_id,ok.at_hits B _ (fun a => affine_hit b c L _) ?_⟩
    have cont := (affineOrdinaryMap_analytic c b L.symm b).continuousAt
    have lim := cont.tendsto.comp B.ordinary_converges
    rw [affineOrdinaryMap_base] at lim
    simpa only [sample,affinePacketInput_ordinary,Function.comp_def,id_eq] using lim
  | @passive n q b r u hu =>
    refine ⟨id,strictMono_id,ok.at_hits B _ ?_ ?_⟩
    · intro a
      exact passiveInputProjection_insert _ _ _ _ _
    · apply tendsto_pi_nhds.mpr
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [sample,passiveInputInsert,Fin.append_left,Function.comp_apply,id_eq] using
          tendsto_pi_nhds.mp B.ordinary_converges j
      · simpa only [sample,passiveInputInsert,Fin.append_left,Fin.append_right] using
          tendsto_pi_nhds.mp hu j
  | «section» l =>
    let W := ((Move.section l).rawSlots Y ok 0).core
    let x := remove l k ∘ B.point
    have ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 (0 : Space l)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa only [x,Function.comp_apply,remove,Fin.append_left,Pi.zero_apply] using
        tendsto_pi_nhds.mp B.ordinary_converges i.castSucc
    have free (a : ℕ) (i : Fin k) :
        x a (Fin.natAdd l i) = B.point a (Fin.natAdd (l + 1) i) := by
      simp only [x,Function.comp_apply,remove,Fin.append_right]
    have room : ∀ᶠ a in atTop, x a ∈ W.realDomain := by
      filter_upwards [ord.eventually (W.ordinaryDomain_open.mem_nhds W.ordinary_contains)]
        with a ha
      apply (W.real_domain_product _).mpr
      have domain : W.freeDomain = (Y 0).core.freeDomain := (ok.pulls (Move.section l) Y 0).1
      refine ⟨ha,?_⟩
      simp only [domain,free]
      exact (((Y 0).core.real_domain_product _).mp (B.admissible a)).2
    exact regimeAt_of_free_tail B W x room ord free

#print axioms RawPull.at_hits
#print axioms RawPull.selected_regime

end Hilbert16.CleanRoom.Move
