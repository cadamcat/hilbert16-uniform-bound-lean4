import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
/-! # Composition of numerical prepared output certificates -/

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q W : PacketCore Tag F n b}

private lemma preparedOutput_kappa_mul (k₂ k₁ eta : ℝ) :
    k₂ * (k₁ * eta) = (k₂ * k₁) * eta :=
  (mul_assoc k₂ k₁ eta).symm

private lemma preparedOutput_offset_add (k₂ k₁ c c₁ c₂ : ℝ) :
    k₂ * (k₁ * c + c₁) + c₂ = (k₂ * k₁) * c + (k₂ * c₁ + c₂) := by
  rw [mul_add, ← mul_assoc, add_assoc]

private lemma preparedOutput_join_bound (k₂ k₁ eta c c₁ c₂ V : ℝ) :
    (k₂ * (k₁ * eta)) * V + (k₂ * (k₁ * c + c₁) + c₂) =
      ((k₂ * k₁) * eta) * V + ((k₂ * k₁) * c + (k₂ * c₁ + c₂)) := by
  rw [preparedOutput_kappa_mul, preparedOutput_offset_add]

/-- Output relations compose when the middle rooms contain the base rooms.
Source: 04-calculus.tex:245–313,407–429.

Reuse the original safe-column, cutoff-source and reserved-join composition.
From the two fixed coefficient witnesses choose kappa2*kappa1 and
kappa2*c01+c02 before all eta,c. Apply the cutoff transports successively
using hroom, and the later-join transports successively; normalize the resulting
scalar expressions. The nonnegative intermediate levels follow from the witnesses.
-/
theorem PreparedBoundsOutput.trans {R R' R'' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation Q (A'.test i)}
    {A'' : ControlledPacketTests F b R'' ι} {E'' : ∀ i, PacketEvaluation W (A''.test i)}
    {B : DifferentiatedPacketBounds A E} {B' : DifferentiatedPacketBounds A' E'}
    {B'' : DifferentiatedPacketBounds A'' E''}
    (h₁ : PreparedBoundsOutput B B') (h₂ : PreparedBoundsOutput B' B'')
    (hroom : ∀ i sign j, ((A.test i).geometry.room sign j).domain ⊆
      ((A'.test i).geometry.room sign j).domain) :
    PreparedBoundsOutput B B'' where
  safe_columns := fun i u hu => h₂.safe_columns i u (h₁.safe_columns i u hu)
  sources := by
    intro s'' hs''
    obtain ⟨s', hs', hm', hsg', hb', hact', hcost'⟩ := h₂.sources s'' hs''
    obtain ⟨s, hs, hm, hsg, hb, hact, hcost⟩ := h₁.sources s' hs'
    exact ⟨s, hs, hm.trans hm', hsg.trans hsg', hb.trans hb', hact'.trans hact,
      fun z hz => (hcost' z hz).trans (hcost z (hact' hz))⟩
  joins := by
    intro s'' j hs''
    obtain ⟨s', hs', hm', hsg', hb', hact', hres'⟩ := h₂.joins s'' j hs''
    obtain ⟨s, hs, hm, hsg, hb, hact, hres⟩ := h₁.joins s' j hs'
    exact ⟨s, hs, hm.trans hm', hsg.trans hsg', hb.trans hb', hact'.trans hact,
      hres.trans hres'⟩
  loss_transport := by
    obtain ⟨k₁, c₀₁, hk₁, hc₀₁, hcut₁, hjoin₁⟩ := h₁.loss_transport
    obtain ⟨k₂, c₀₂, hk₂, hc₀₂, hcut₂, hjoin₂⟩ := h₂.loss_transport
    refine ⟨k₂ * k₁, k₂ * c₀₁ + c₀₂, mul_nonneg hk₂ hk₁,
      add_nonneg (mul_nonneg hk₂ hc₀₁) hc₀₂, ?_, ?_⟩
    · intro eta c heta hc i sign j z cost hz hB
      have hkη : 0 ≤ k₁ * eta := mul_nonneg hk₁ heta
      have hkc : 0 ≤ k₁ * c + c₀₁ := add_nonneg (mul_nonneg hk₁ hc) hc₀₁
      have hmid := hcut₁ eta c heta hc i sign j z cost hz hB
      have hfin := hcut₂ (k₁ * eta) (k₁ * c + c₀₁) hkη hkc i sign j z cost
        (hroom i sign j hz) hmid
      rw [preparedOutput_kappa_mul k₂ k₁ eta,
        preparedOutput_offset_add k₂ k₁ c c₀₁ c₀₂] at hfin
      exact hfin
    · intro eta c heta hc i j z hJ
      have hkη : 0 ≤ k₁ * eta := mul_nonneg hk₁ heta
      have hkc : 0 ≤ k₁ * c + c₀₁ := add_nonneg (mul_nonneg hk₁ hc) hc₀₁
      have hmid := hjoin₁ eta c heta hc i j z hJ
      have hfin := hjoin₂ (k₁ * eta) (k₁ * c + c₀₁) hkη hkc i j z hmid
      rw [preparedOutput_join_bound k₂ k₁ eta c c₀₁ c₀₂
        ((A''.test i).path.joinCost j z.re)] at hfin
      exact hfin

end Hilbert16.Blueprint
