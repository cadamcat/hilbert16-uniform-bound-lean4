import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
/-! # Clear points for the analytic-operation window

A lower good contour reads the collar at the entrance of the next band and the whole owning fringe above it.
Below the real ray the first band is read using the other lateral determination at the common root mark.
Source: `02-flags.tex:581–634`; `03-separation.tex:115–130,276–277`; `04-calculus.tex:197–205`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Filter Hilbert16.Blueprint
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {O R : PacketRequest m n k b} {T : PacketTest F n b O} {U : PacketTest F n b R}
  {sign : Bool} {j : Fin m} {z : ℂ}

/-- The first band below the ray lies in the band of the other sign. -/
theorem belowSide_other_sign (first : j.val = 0) (inside : z ∈ (T.geometry.room sign j).domain)
    (low : signedHeight sign z ≤ 0) : z ∈ (T.geometry.room (!sign) j).belowSide := by
  have height : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have upward : 0 ≤ signedHeight (!sign) z := by rw [height]; exact neg_nonneg.mpr low
  have common := (T.geometry.common_start sign j).symm.trans_lt inside.1
  let room := T.geometry.room (!sign) j
  have began : room.start < z.re := (T.geometry.common_start (!sign) j).trans_lt common
  have firstLow : room.lower z.re < 0 := by
    have ray := (T.geometry.root_ray j first (!sign) z.re began).2.1
    simpa [signedHeight] using ray
  have good : signedHeight (!sign) z < room.good z.re := by
    have limit := T.geometry.first_lower j first sign z.re common
    have lower := inside.2.1
    rw [height]
    change -(T.geometry.room sign j).lower z.re ≤ room.good z.re at limit
    linarith
  have order := room.ordered z.re began
  have collar := room.collar_positive z.re began
  have buffer := room.side_positive z.re began
  exact ⟨⟨began, firstLow.trans_le upward, by linarith [order.2.1, order.2.2]⟩, by linarith [order.2.1]⟩

variable {Tag : Type} {K : PacketCore Tag F n b}

private theorem rawSignGerm {α : PacketLabel m} (first : α.1 = 0) {tag : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (K.raw (!sign) α) tag x) (r' : RepresentativeAt (K.raw sign α) tag x) :
    (K.raw (!sign) α).value r.representative =ᶠ[𝓝 x] (K.raw sign α).value r'.representative := by
  have root : α = PacketLabel.root m := by
    obtain ⟨depth, coordinates⟩ := α
    obtain rfl : depth = 0 := first
    exact congrArg _ (funext fun i => i.elim0)
  subst α
  obtain ⟨central⟩ := K.root_coverage (!sign) r.representative x r.contains
  have centralLift := central.same_lift.trans r.same_lift
  filter_upwards [((K.raw (!sign) (PacketLabel.root m)).domain_open r.representative).mem_nhds r.contains,
    ((K.raw sign (PacketLabel.root m)).domain_open r'.representative).mem_nhds r'.contains,
    (K.central.domain_open central.representative).mem_nhds central.contains] with y left right mid
  exact (K.root_identity (!sign) tag y ⟨r.representative, left, r.same_lift⟩
    ⟨central.representative, mid, centralLift⟩).trans
    (K.root_identity sign tag y ⟨r'.representative, right, r'.same_lift⟩
      ⟨central.representative, mid, centralLift⟩).symm

/-- First-band estimates transfer between representatives of the two lateral raws at the same mark. -/
theorem firstBandRead_of_otherSign {M weight ε : ℝ} {logs : Fin k → ℝ} {tag : Tag} {x : ComplexSpace (n + k)}
    (first : j.val = 0) (r : RepresentativeAt (K.raw (!sign) ⟨j.castSucc, 0⟩) tag x)
    (r' : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag x)
    (read : BandRead K R M weight ε logs r) : BandRead K R M weight ε logs r' := by
  have germ := rawSignGerm (α := ⟨j.castSucc, 0⟩) (Fin.ext first) r r'
  have jets (word : List (ComplexDerivativeSlot (n + k))) := (complexIndependentJet_eventuallyEq germ word).eq_of_nhds
  refine ⟨fun word mem ordinary => ?_, fun word mem ordinary => ?_, fun word mem l earliest later => ?_⟩
  · rw [← jets word]
    exact read.ordinary word mem ordinary
  · rw [← jets word]
    exact read.close word mem ordinary
  · rw [← jets word]
    exact read.free word mem l earliest later

end Hilbert16.CleanRoom.PositiveAnalytic
