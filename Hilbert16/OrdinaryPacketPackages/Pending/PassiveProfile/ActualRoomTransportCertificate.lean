import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomLabelGrowth
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private theorem requestedBackgroundLabel_of_domainUses_eq {m n k : ℕ} {b : Space n}
    {L L' : PacketRequest m n k b} (hu : L.domainUses = L'.domainUses) {sign : Bool}
    {j : Fin m} {α : Space j.val} {l : Fin m} (h : RequestedBackgroundLabel L sign j α l) :
    RequestedBackgroundLabel L' sign j α l := by
  unfold RequestedBackgroundLabel at h ⊢
  rw [← hu]
  exact h

private theorem packetLabelGrowth_of_sameShape {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R L L' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ}
    (h : L.SameGrowthShape L') (hL' : PacketLabelGrowth A E L' K) : PacketLabelGrowth A E L K := by
  unfold PacketLabelGrowth at hL' ⊢
  obtain ⟨H, hcmp, hAt⟩ := hL'
  obtain ⟨hl, hu, -, hd⟩ := h
  have hmain : ∀ (T : PacketTest F n b R) sign α z,
      T.MainDemandAt L sign α z → T.MainDemandAt L' sign α z := by
    intro T sign α z hdem
    unfold PacketTest.MainDemandAt at hdem ⊢
    rw [← hl, ← hu]
    exact hdem
  have hback : ∀ (T : PacketTest F n b R) l sign α z,
      T.BackgroundDemandAt L l sign α z → T.BackgroundDemandAt L' l sign α z := by
    intro T l sign α z hdem
    unfold PacketTest.BackgroundDemandAt at hdem ⊢
    rw [← hu]
    exact hdem
  refine ⟨H, hcmp, ?_, ?_, ?_, ?_⟩
  · intro i sign j α word hword z hz
    exact hAt.raw_growth i sign j α word (by rw [← hd]; exact hword) z
      ⟨hz.1, hmain _ _ _ _ hz.2⟩
  · intro i sign j α word hword z hz hdem
    exact hAt.side_growth i sign j α word (by rw [← hd]; exact hword) z hz
      (hmain _ _ _ _ hdem)
  · intro i sign j α l hbg word hword z hz hwin hdem
    exact hAt.background_raw_growth i sign j α l
      (requestedBackgroundLabel_of_domainUses_eq hu hbg) word
      (by rw [← hd]; exact hword) z hz hwin (hback _ _ _ _ _ hdem)
  · intro i sign j α l hbg word hword z hz hwin hdem
    exact hAt.background_raw_side i sign j α l
      (requestedBackgroundLabel_of_domainUses_eq hu hbg) word
      (by rw [← hd]; exact hword) z hz hwin (hback _ _ _ _ _ hdem)

private theorem passiveActualRoom_growthExtension
    {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (L : PacketRequest m n k b) (hL : L.GrowthExtension (R.withRoom O)) :
    (L.withRoom R.ordinary).GrowthExtension R := by
  let Lnorm := L.withRoom R.ordinary
  rcases hL.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, _, _, hreq⟩
  have href : Lnorm.Refines R :=
    ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, fun _ hz => hz, fun _ hz => hz, hreq⟩
  exact ⟨href, hL.retainedJoins, hd, hL.maximumJoinEpsilon, hL.normalizations,
    hL.jetOrder, hL.taylorOrder, hL.backstep, hL.angularBufferPowers,
    hL.safeIntervalLength, hL.collarWindowConstant⟩

private theorem packetLabelGrowth_of_eq_heq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A A' : ControlledPacketTests F b R ι} (hA : A = A')
    {E : ∀ a, PacketEvaluation C (A.test a)}
    {E' : ∀ a, PacketEvaluation C (A'.test a)}
    (hE : HEq E E')
    (L : PacketRequest m n k b) (K : ℝ)
    (h : PacketLabelGrowth A E L K) :
    PacketLabelGrowth A' E' L K := by
  subst hA
  cases eq_of_heq hE
  exact h

private theorem passiveActualRoom_imageAlong_trans
    {Tag₀ Tag Tag' : Type} {m n₀ n n' k₀ k k' : ℕ}
    {F₀ : FlagSignature m k₀} {F : FlagSignature m k} {F' : FlagSignature m k'}
    {b₀ : Space n₀} {b : Space n} {b' : Space n'}
    {C₀ : PacketCore Tag₀ F₀ n₀ b₀} {C : PacketCore Tag F n b} {C' : PacketCore Tag' F' n' b'}
    {plan₀ : ∀ R : PacketRequest m n₀ k₀ b₀, PlannedPacketRequest C₀ R}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {plan' : ∀ R : PacketRequest m n' k' b', PlannedPacketRequest C' R}
    {V₀ : PacketAvailability C₀ plan₀} {V : PacketAvailability C plan} {V' : PacketAvailability C' plan'}
    {base : V.History → V₀.History} {base' : V'.History → V.History}
    {rate₀ rate rate' : ℝ}
    {R₀ : PacketRequest m n₀ k₀ b₀} {R : PacketRequest m n k b} {R' : PacketRequest m n' k' b'}
    {S₀ : SelectedHistoryFamily V₀ rate₀ R₀}
    {S : SelectedHistoryFamily V rate R}
    {S' : SelectedHistoryFamily V' rate' R'}
    (h₀ : S₀.ImageAlong base S) (h₁ : S.ImageAlong base' S') :
    S₀.ImageAlong (fun h => base (base' h)) S' := by
  refine ⟨fun q => ?_, fun e he => ?_, fun e he => ?_⟩
  · dsimp only
    rw [h₁.1 q, h₀.1 q]
  · obtain ⟨t, ht, heq₁⟩ := h₀.2.1 e he
    obtain ⟨u, hu, heq₂⟩ := h₁.2.1 t ht
    exact ⟨u, hu, heq₁.trans heq₂⟩
  · obtain ⟨t, ht, heq₁⟩ := h₁.2.2 e he
    obtain ⟨u, hu, heq₂⟩ := h₀.2.2 t ht
    exact ⟨u, hu, heq₁.trans heq₂⟩

/-- A room copy retains a transported certificate when its growth constants
depend only on the finite label-growth shape.
Source: 03-separation.tex:91–112;04-calculus.tex:288–304. -/
/- Compose the two ImageAlong history maps and threshold comparisons.
For label growth of L at the copied request, replace only L's room by
the original R.ordinary to get an original growth extension. Shape
invariance gives the SAME numerical constant; copy the four estimates
with passiveActualRoom_labelGrowthAt and rewrite the supplied family
and evaluation identities. Do not assume arbitrary constants ignore rooms. -/
theorem passiveActualRoom_transportCertificate
    {Tag₀ Tag : Type} {m n₀ n k₀ k : ℕ}
    {F₀ : FlagSignature m k₀} {F : FlagSignature m k}
    {b₀ : Space n₀} {b : Space n}
    {C₀ : PacketCore Tag₀ F₀ n₀ b₀} {C : PacketCore Tag F n b}
    {plan₀ : ∀ R : PacketRequest m n₀ k₀ b₀, PlannedPacketRequest C₀ R}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V₀ : PacketAvailability C₀ plan₀} {V : PacketAvailability C plan}
    (U₀ : UniformForwardAnchorProduction C₀ plan₀ V₀)
    (base : V.History → V₀.History) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (sameShape : ∀ L L' : PacketRequest m n k b,
      L.SameGrowthShape L' → growthBound L = growthBound L')
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R)
    (certified : U₀.TransportCertificate base rateConstant growthBound R S)
    (O : OrdinaryRoom n b)
    (values : ∀ a sign j z, z ∈ ((S.family.test a).geometry.room sign j).domain →
      (S.family.test a).ordinary.value z ∈ O.larger)
    (S' : SelectedHistoryFamily (passiveActualRoomAvailability V) rateConstant (R.withRoom O))
    (family : S'.family = passiveFamilyWithOrdinaryRoom S.family O values)
    (evaluation : HEq S'.evaluation
      (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (S.evaluation a)))
    (image : S.ImageAlong (fun h : PassiveActualRoomHistory V => h.old) S') :
    U₀.TransportCertificate (V' := passiveActualRoomAvailability V)
      (fun h => base h.old) rateConstant growthBound (R.withRoom O) S' := by
  obtain ⟨⟨R₀, S₀, himage₀, hcert₀⟩, hgrowthS⟩ := certified
  refine ⟨⟨R₀, S₀, ?_, hcert₀⟩, ?_⟩
  · exact passiveActualRoom_imageAlong_trans himage₀ image
  · intro L hL
    let Lnorm := L.withRoom R.ordinary
    have hExt : Lnorm.GrowthExtension R :=
      passiveActualRoom_growthExtension R O L hL
    have hShape : Lnorm.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
    have hK : growthBound Lnorm = growthBound L :=
      sameShape Lnorm L hShape
    have hGrowthNorm := hgrowthS Lnorm hExt
    obtain ⟨H, hcmp, hAt⟩ := hGrowthNorm
    have hAt' := passiveActualRoom_labelGrowthAt S.family S.evaluation O values Lnorm H (growthBound Lnorm) hAt
    have hGrowthNorm' : PacketLabelGrowth (passiveFamilyWithOrdinaryRoom S.family O values)
        (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (S.evaluation a))
        Lnorm (growthBound Lnorm) :=
      ⟨H, hcmp, hAt'⟩
    have hGrowthS'Norm : PacketLabelGrowth S'.family S'.evaluation Lnorm (growthBound Lnorm) :=
      packetLabelGrowth_of_eq_heq family.symm evaluation.symm Lnorm (growthBound Lnorm) hGrowthNorm'
    have hGrowthS'L : PacketLabelGrowth S'.family S'.evaluation L (growthBound Lnorm) :=
      packetLabelGrowth_of_sameShape (L := L) (L' := Lnorm) ⟨rfl, rfl, rfl, rfl⟩ hGrowthS'Norm
    rw [hK] at hGrowthS'L
    exact hGrowthS'L

end Hilbert16.OrdinaryPacketPackages

