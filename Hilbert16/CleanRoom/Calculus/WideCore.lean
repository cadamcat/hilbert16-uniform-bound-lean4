import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.TerminalModels.RealFactorCharts
/-! # A scalar on another real room of its frame

The raw functions, the logarithms and the backgrounds of a packet are defined on complex domains and do not
mention the real room. When the root raw of an atlas has a representative at the real determination of
every point of a product room inside the real room of a chart, the atlas with the frame of this chart is a
packet on this product room.
Source: `04-calculus.tex:46–77,90–158,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem append_mem_productSet {U : Set (Space n)} {V : Set (Space k)} {v : Space n} {p : Space k} :
    Fin.append v p ∈ productSet U V ↔ v ∈ U ∧ p ∈ V := by
  simp only [productSet, mem_setOf_eq, Fin.append_left, Fin.append_right]

theorem eq_append (x : Space (n + k)) :
    x = Fin.append (fun j => x (Fin.castAdd k j)) (fun j => x (Fin.natAdd n j)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- An atlas has its root raw at the real determination of the points of a real set. -/
def RootReads (D : PacketCore Tag F n b) (atlas : PacketAtlas Tag F n b) (U : Set (Space n)) (V : Set (Space k)) :
    Prop :=
  ∀ v ∈ U, ∀ p ∈ V, ∀ sign, Nonempty (RepresentativeAt (atlas.raw sign (PacketLabel.root m))
    (D.realLift (Fin.append v p)) (Blueprint.complexify (Fin.append v p)))

section Wide

variable (D : PacketCore Tag F n b) (atlas : PacketAtlas Tag F n b) {U : Set (Space n)} {V : Set (Space k)}

theorem RootReads.central {D : PacketCore Tag F n b} {atlas : PacketAtlas Tag F n b} (reads : RootReads D atlas U V)
    {x : Space (n + k)} (hx : x ∈ productSet U V) :
    Nonempty (RepresentativeAt atlas.central (D.realLift x) (fun j => (x j : ℂ))) := by
  obtain ⟨r⟩ := reads _ hx.1 _ hx.2 true
  rw [← eq_append x] at r
  obtain ⟨c⟩ := atlas.root_coverage true r.representative _ r.contains
  exact ⟨⟨c.representative, c.contains, c.same_lift.trans r.same_lift⟩⟩

open Classical in
/-- The atlas with the frame of the chart on a product room where its root raw is read.
Source: `04-calculus.tex:46–77,90–158`. -/
def wideCore (hU : IsOpen U) (contains : b ∈ U) (hV : IsOpen V) (inside : productSet U V ⊆ D.realDomain)
    (reads : RootReads D atlas U V) : PacketCore Tag F n b :=
  { atlas, D with
    realDomain := productSet U V
    realDomain_open := productSet_open U V hU hV
    ordinaryDomain := U
    ordinaryDomain_open := hU
    ordinary_contains := contains
    freeDomain := V
    freeDomain_open := hV
    real_domain_product := fun _ => Iff.rfl
    realLift_locally_fixed := fun x hx => by
      obtain ⟨O, opened, mem, fixed⟩ := D.realLift_locally_fixed x (inside hx)
      exact ⟨O ∩ productSet U V, opened.inter (productSet_open U V hU hV), ⟨mem, hx⟩,
        fun y hy => ⟨hy.2, (fixed y hy.1).2⟩⟩
    realCentral := fun _ hx => (reads.central hx).some
    realRawRoot := fun sign x hx => by
      obtain ⟨r⟩ := reads _ hx.1 _ hx.2 sign
      rw [← eq_append x] at r
      exact ⟨r⟩
    realFunction := fun x => if h : x ∈ productSet U V then (reads.central h).some.value else 0
    realFunction_analytic := fun x hx => by
      let r := (reads.central hx).some
      have holomorphic : AnalyticAt ℝ (fun y : Space (n + k) => atlas.central.value r.representative
          (complexifyLinear (n + k) y)) x := by
        refine AnalyticAt.comp ?_ ((complexifyLinear (n + k)).analyticAt x)
        exact (atlas.central_holomorphic r.representative _ r.contains).restrictScalars
      refine holomorphic.congr ?_
      obtain ⟨O, opened, mem, fixed⟩ := D.realLift_locally_fixed x (inside hx)
      have there : ∀ᶠ y in 𝓝 x, complexifyLinear (n + k) y ∈ atlas.central.domain r.representative :=
        (complexifyLinear (n + k)).continuous.continuousAt.eventually
          ((atlas.central.domain_open _).mem_nhds r.contains)
      filter_upwards [opened.mem_nhds mem, (productSet_open U V hU hV).mem_nhds hx, there] with y hy member here
      change _ = if h : y ∈ productSet U V then (reads.central h).some.value else 0
      rw [dif_pos member]
      let r' := (reads.central member).some
      exact atlas.central.overlap r.representative r'.representative
        (r.same_lift.trans ((fixed y hy).2.symm.trans r'.same_lift.symm)) ⟨here, r'.contains⟩
    realFunction_identity := fun x hx => by
      change _ = if h : x ∈ productSet U V then (reads.central h).some.value else 0
      rw [dif_pos hx]
    realLogarithm := fun x hx => D.realLogarithm x (inside hx)
    realBackground := fun x hx => D.realBackground x (inside hx)
    realScaleFunction := D.realScaleFunction
    realScale_analytic := D.realScale_analytic.mono inside
    realScale_identity := fun x hx => D.realScale_identity x (inside hx)
    realBackgroundFunction := D.realBackgroundFunction
    realBackground_analytic := D.realBackground_analytic.mono inside
    realBackground_identity := fun x hx => D.realBackground_identity x (inside hx)
    real_logarithm_values := fun x hx => D.real_logarithm_values x (inside hx)
    real_background_values := fun x hx => D.real_background_values x (inside hx)
    real_background_bounded := by
      obtain ⟨M, positive, bound⟩ := D.real_background_bounded
      exact ⟨M, positive, fun x hx => bound x (inside hx)⟩ }

variable {D atlas} {hU : IsOpen U} {contains : b ∈ U} {hV : IsOpen V} {inside : productSet U V ⊆ D.realDomain}
  {reads : RootReads D atlas U V}

/-- The value of the scalar on the room is the value of every representative of its atlas there. -/
theorem wideCore_value {x : Space (n + k)} (hx : x ∈ productSet U V)
    (r : RepresentativeAt atlas.central (D.realLift x) (fun j => (x j : ℂ))) :
    (wideCore D atlas hU contains hV inside reads).realFunction x = r.value := by
  rw [← (wideCore D atlas hU contains hV inside reads).realFunction_identity x hx]
  let r' := (reads.central hx).some
  exact atlas.central.overlap r'.representative r.representative (r'.same_lift.trans r.same_lift.symm)
    ⟨r'.contains, r.contains⟩

/-- A packet with this atlas and the real determination of the chart agrees with the scalar on the common room. -/
theorem wideCore_agrees {K : PacketCore Tag F n b} (own : K.toPacketAtlas = atlas) {x : Space (n + k)}
    (lift : K.realLift x = D.realLift x) (hx : x ∈ productSet U V) (hK : x ∈ K.realDomain) :
    (wideCore D atlas hU contains hV inside reads).realFunction x = K.realFunction x := by
  subst own
  have r := K.realCentral x hK
  rw [← K.realFunction_identity x hK]
  exact (wideCore_value hx ⟨(K.realCentral x hK).representative, (K.realCentral x hK).contains,
    (K.realCentral x hK).same_lift.trans lift⟩)

#print axioms wideCore
#print axioms wideCore_value
#print axioms wideCore_agrees

end Wide

end Hilbert16.CleanRoom
