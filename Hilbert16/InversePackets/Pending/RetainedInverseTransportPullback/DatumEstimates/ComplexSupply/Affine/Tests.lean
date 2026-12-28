import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Packet tests carried back and forth by an affine ordinary change

Carrying a packet test to the new germ point and back returns the same test,
in both orders: only the ordinary test changes, and the two affine changes are
inverse to each other. Finite-jet equivalence at a real point of both ordinary
domains is carried to the new germ point, and the real parts of the complex
samples of a controlled family lie in its ordinary domains.
Source: 04-calculus.tex:34–41,185–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.AffineSupply

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}

theorem affineOrdinaryMap_symm_apply (L : Space n ≃L[ℝ] Space n) (t : Space n) :
    affineOrdinaryMap c b L.symm (affineOrdinaryMap b c L t) = t := by
  simp only [affineOrdinaryMap, map_add, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  abel

/-- Ordinary tests are determined by their domain, values, start, width and
real reference. -/
theorem ordinaryTest_eq {N : ℕ} {T U : OrdinaryTest n b N} (hd : T.domain = U.domain)
    (hv : T.value = U.value) (hs : T.start = U.start) (hw : T.halfWidth = U.halfWidth)
    (hr : T.real_reference = U.real_reference) : T = U := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := U
  dsimp only at hd hv hs hw hr
  subst hd hv hs hw hr
  rfl

/-- The inverse change undoes the change of an ordinary test. -/
theorem affineOrdinaryTest_symm_affineOrdinaryTest (L : Space n ≃L[ℝ] Space n) {N : ℕ}
    (T : OrdinaryTest n b N) :
    affineOrdinaryTest c b L.symm (affineOrdinaryTest b c L T) = T :=
  ordinaryTest_eq rfl (funext fun z => complexAffineOrdinary_left_inv c b L.symm (T.value z))
    rfl rfl (funext fun u => affineOrdinaryMap_symm_apply L.symm (T.real_reference u))

/-- The change undoes the inverse change of an ordinary test. -/
theorem affineOrdinaryTest_affineOrdinaryTest_symm (L : Space n ≃L[ℝ] Space n) {N : ℕ}
    (T : OrdinaryTest n c N) :
    affineOrdinaryTest b c L (affineOrdinaryTest c b L.symm T) = T := by
  have h := affineOrdinaryTest_symm_affineOrdinaryTest (b := c) (c := b) L.symm T
  rwa [ContinuousLinearEquiv.symm_symm] at h

/-- Packet tests of one request with the same path, geometry, ordinary test and
working anchor are equal. -/
theorem packetTest_eq {R : PacketRequest m n k b} {T U : PacketTest F n b R}
    (hp : T.path = U.path) (hg : HEq T.geometry U.geometry) (ho : T.ordinary = U.ordinary)
    (ha : T.workingAnchor = U.workingAnchor) : T = U := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := T
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := U
  dsimp only at hp hg ho ha
  subst hp ho ha
  cases hg
  rfl

/-- An old test carried to the new germ point and back is the same old test. -/
theorem pushPacketTest_pullPacketTest (L : Space n ≃L[ℝ] Space n)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    pushPacketTest b c L (pullPacketTest b c L T) = T :=
  packetTest_eq rfl HEq.rfl (affineOrdinaryTest_symm_affineOrdinaryTest L T.ordinary) rfl

/-- A new test carried to the old germ point and back is the same new test. -/
theorem pullPacketTest_pushPacketTest (L : Space n ≃L[ℝ] Space n)
    {W : PacketRequest m n k b} (T : PacketTest F n c (pullRequest b c L W)) :
    pullPacketTest b c L (pushPacketTest b c L T) = T :=
  packetTest_eq rfl HEq.rfl (affineOrdinaryTest_affineOrdinaryTest_symm L T.ordinary) rfl

/-- Finite-jet equivalence of old tests at a real point of both ordinary
domains gives finite-jet equivalence of the tests carried to the new germ
point. Source: 04-calculus.tex:223–229. -/
theorem testsJetEquivalent_pull (L : Space n ≃L[ℝ] Space n) {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} {r : ℕ} {z : ℂ}
    (hT : (z.re : ℂ) ∈ T.ordinary.domain) (hU : (z.re : ℂ) ∈ U.ordinary.domain)
    (h : TestsJetEquivalent r T U z) :
    TestsJetEquivalent r (pullPacketTest b c L T) (pullPacketTest b c L U) z := by
  obtain ⟨hfree, hval, hjet⟩ := h
  refine ⟨hfree, ?_, ?_⟩
  · change complexAffineOrdinary c b L.symm (T.ordinary.value z) =
      complexAffineOrdinary c b L.symm (U.ordinary.value z)
    rw [hval]
  · intro a ha j
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have href : T.ordinary.real_reference z.re = U.ordinary.real_reference z.re := by
        funext i
        exact Complex.ofReal_injective (hjet 0 ha i)
      change ((affineOrdinaryMap c b L.symm (T.ordinary.real_reference z.re) j : ℝ) : ℂ) =
        ((affineOrdinaryMap c b L.symm (U.ordinary.real_reference z.re) j : ℝ) : ℂ)
      rw [href]
    · change realJet a (fun v => ((((c - L.symm b) + L.symm.toContinuousLinearMap
          (T.ordinary.real_reference v)) j : ℝ) : ℂ)) z.re =
        realJet a (fun v => ((((c - L.symm b) + L.symm.toContinuousLinearMap
          (U.ordinary.real_reference v)) j : ℝ) : ℂ)) z.re
      rw [realJet_affine_image (testRealDomain_open T.ordinary) hT
          (testReference_smooth T.ordinary) _ _ j hpos,
        realJet_affine_image (testRealDomain_open U.ordinary) hU
          (testReference_smooth U.ordinary) _ _ j hpos]
      exact Finset.sum_congr rfl fun i _ => by rw [hjet a ha i]

/-- A sample past the working anchor of a member of a controlled family has its
real part in the member's ordinary domain. Source: 04-calculus.tex:46–77. -/
theorem re_mem_ordinary_domain {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m) {z : ℂ}
    (hanchor : (A.test i).workingAnchor ≤ z.re) :
    ((z.re : ℝ) : ℂ) ∈ (A.test i).ordinary.domain := by
  apply A.ordinary_forward_strip i
  · exact (A.test i).commonStart_lt_workingAnchor.trans_le hanchor
  · exact (sub_le_self _ R.backstep_nonnegative).trans hanchor
  · rw [Complex.ofReal_im, abs_zero]
    exact (A.test i).ordinary.halfWidth_positive

end Hilbert16.InversePackets.DatumEstimates.AffineSupply
