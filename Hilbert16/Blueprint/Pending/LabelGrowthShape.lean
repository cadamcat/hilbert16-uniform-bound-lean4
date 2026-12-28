import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Label growth reads only the shape of the smaller request -/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. `PacketLabelGrowth A E L K` (PacketBounds.lean:323–331) is `∃ H, (expressions) ∧
PacketLabelGrowthAt A E L H K`, and the four fields of `PacketLabelGrowthAt` (PacketBounds.lean:293–321)
read `L` only through `L.labels`, `L.derivatives` and `RequestedBackgroundLabel L` (PacketBounds.lean:123–125:
through `L.domainUses`). From `h : L.SameGrowthShape L'` (labels, uses, transitions, words equal;
RequestShape.lean) take the same `H` and rewrite each membership (`h.1 ▸`, `h.2.1 ▸`, `h.2.2.2 ▸`), or
`obtain ⟨hl, hu, -, hd⟩ := h` and `simp only [PacketLabelGrowth, PacketLabelGrowthAt,
RequestedBackgroundLabel, hl, hu, hd]` on the hypothesis. At most about 30 proof lines.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
/-- A background-tree label requested by a request is requested by every request with the same
domain uses. Source: 03-separation.tex:93–103. -/
private theorem requestedBackgroundLabel_of_domainUses_eq {m n k : ℕ} {b : Space n}
    {L L' : PacketRequest m n k b} (hu : L.domainUses = L'.domainUses) {sign : Bool}
    {j : Fin m} {α : Space j.val} {l : Fin m} (h : RequestedBackgroundLabel L sign j α l) :
    RequestedBackgroundLabel L' sign j α l := by
  unfold RequestedBackgroundLabel at h ⊢
  rw [← hu]
  exact h

/-- A main demand of a request is a main demand of every request with the same labels and domain
uses. Source: 03-separation.tex:91–112,132–147. -/
private theorem mainDemandAt_of_shape {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {S S' : PacketRequest m n k b}
    (hl : S.labels = S'.labels) (hu : S.domainUses = S'.domainUses) {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt S sign α z) : T.MainDemandAt S' sign α z := by
  unfold PacketTest.MainDemandAt at h ⊢
  rw [← hl, ← hu]
  exact h

/-- A background demand of a request is a background demand of every request with the same domain
uses. Source: 03-separation.tex:115–172. -/
private theorem backgroundDemandAt_of_shape {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {S S' : PacketRequest m n k b}
    (hu : S.domainUses = S'.domainUses) {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (h : T.BackgroundDemandAt S l sign α z) : T.BackgroundDemandAt S' l sign α z := by
  unfold PacketTest.BackgroundDemandAt at h ⊢
  rw [← hu]
  exact h

/-- Label growth of a request is label growth of every request of the same shape, at the same
constant. Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
theorem PacketLabelGrowth.of_sameShape {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R L L' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ}
    (h : L.SameGrowthShape L') (hL' : PacketLabelGrowth A E L' K) : PacketLabelGrowth A E L K := by
  unfold PacketLabelGrowth at hL' ⊢
  obtain ⟨H, hcmp, hAt⟩ := hL'
  obtain ⟨hl, hu, -, hd⟩ := h
  refine ⟨H, hcmp, ?_, ?_, ?_, ?_⟩
  · intro i sign j α word hword z hz
    exact hAt.raw_growth i sign j α word (by rw [← hd]; exact hword) z
      ⟨hz.1, mainDemandAt_of_shape hl hu hz.2⟩
  · intro i sign j α word hword z hz hr
    exact hAt.side_growth i sign j α word (by rw [← hd]; exact hword) z hz
      (mainDemandAt_of_shape hl hu hr)
  · intro i sign j α l hbg word hword z hz hwin hr
    exact hAt.background_raw_growth i sign j α l
      (requestedBackgroundLabel_of_domainUses_eq hu hbg) word
      (by rw [← hd]; exact hword) z hz hwin (backgroundDemandAt_of_shape hu hr)
  · intro i sign j α l hbg word hword z hz hwin hr
    exact hAt.background_raw_side i sign j α l
      (requestedBackgroundLabel_of_domainUses_eq hu hbg) word
      (by rw [← hd]; exact hword) z hz hwin (backgroundDemandAt_of_shape hu hr)

end Hilbert16.Blueprint
