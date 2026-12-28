import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

private def transportOrdinaryTest {N N' : ℕ} (h : N' = N)
    (test : OrdinaryTest 1 0 N) : OrdinaryTest 1 0 N' := h.symm ▸ test

private theorem transportOrdinaryTest_domain {N N' : ℕ} (h : N' = N)
    (test : OrdinaryTest 1 0 N) : (transportOrdinaryTest h test).domain = test.domain := by
  cases h
  rfl

private theorem transportOrdinaryTest_start {N N' : ℕ} (h : N' = N)
    (test : OrdinaryTest 1 0 N) : (transportOrdinaryTest h test).start = test.start := by
  cases h
  rfl

private theorem transportOrdinaryTest_value {N N' : ℕ} (h : N' = N)
    (test : OrdinaryTest 1 0 N) : (transportOrdinaryTest h test).value = test.value := by
  cases h
  rfl

private theorem transportOrdinaryTest_real_reference {N N' : ℕ} (h : N' = N)
    (test : OrdinaryTest 1 0 N) :
    (transportOrdinaryTest h test).real_reference = test.real_reference := by
  cases h
  rfl

/-- Reuse the identical scalar tests, finite Taylor controls and common bound.
The new rooms are subsets, their backstep cuts move right, and anchors stay
fixed, so the small-jet windows are the same. The value formula is verified on the actual transported target family.
No new family or independent selection is made.
Source: 04-calculus.tex:717–729,746–784,1080–1105. -/
theorem ordinaryAnchorProfileData_transport
    {Tag Tag' : Type} {m n n' k k' : ℕ}
    {F : FlagSignature m k} {F' : FlagSignature m k'}
    {b : Space n} {b' : Space n'}
    {C : PacketCore Tag F n b} {C' : PacketCore Tag' F' n' b'}
    {R : PacketRequest m n k b} {R' : PacketRequest m n' k' b'}
    {T : PacketTargets C R} {T' : PacketTargets C' R'}
    {expressions expressions' : List (RateExpression m)}
    (I : IndependentAnchorTests T expressions) (I' : IndependentAnchorTests T' expressions')
    (profile : OrdinaryAnchorProfileData I)
    (jetOrder : R'.jetOrder = R.jetOrder)
    (taylorOrder : max R'.jetOrder R'.taylorOrder = max R.jetOrder R.taylorOrder)
    (rooms : ∀ q sign j, ((I'.family.test q).geometry.room sign j).domain ⊆
      ((I.family.test q).geometry.room sign j).domain)
    (forward : ∀ q, (I.family.test q).path.start ≤ (I'.family.test q).path.start)
    (anchors : ∀ q, (I'.family.test q).workingAnchor = (I.family.test q).workingAnchor)
    (backstep : ∀ q, (I.family.test q).workingAnchor - R.backstep ≤
      (I'.family.test q).workingAnchor - R'.backstep)
    (values : ∀ q z i, (I'.family.test q).ordinary.value z i = (b' i : ℂ) +
      (profile.scalar q).value z 0 *
        ((T'.point (I'.subsequence q) (Fin.castAdd k' i) : ℂ) - (b' i : ℂ))) :
    Nonempty (OrdinaryAnchorProfileData I') := by
  let scalar' : ℕ → OrdinaryTest 1 0 R'.jetOrder :=
    fun q => transportOrdinaryTest jetOrder (profile.scalar q)
  refine ⟨scalar', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q sign j z hz
    simpa only [scalar', transportOrdinaryTest_domain] using
      profile.domain q sign j (rooms q sign j hz)
  · intro q
    simpa only [scalar', transportOrdinaryTest_start] using
      (profile.start q).trans (backstep q)
  · intro q
    simpa only [scalar', transportOrdinaryTest_value, anchors q] using profile.anchor q
  · intro q sign j z hz
    simpa only [scalar', transportOrdinaryTest_value] using
      profile.range q sign j z (rooms q sign j hz)
  · simpa only [scalar', transportOrdinaryTest_value] using values
  · refine
      { constant := profile.control.constant
        constant_positive := profile.control.constant_positive
        smallJets := profile.control.smallJets
        real_jet_bound := ?_
        positive_jet_small := ?_
        comparison := ?_ }
    · intro q j a ha u hu hf
      have hle' : a ≤ max R.jetOrder R.taylorOrder := by
        rw [← taylorOrder]
        exact ha
      have hu' : (u : ℂ) ∈ (profile.scalar q).domain := by
        simpa only [scalar', transportOrdinaryTest_domain] using hu
      simpa only [scalar', transportOrdinaryTest_real_reference] using
        profile.control.real_jet_bound q j a hle' u hu'
          (le_trans (backstep q) hf)
    · intro L q j a ha hle u hu hf hL
      have hle' : a ≤ max R.jetOrder R.taylorOrder := by
        rw [← taylorOrder]
        exact hle
      have hu' : (u : ℂ) ∈ (profile.scalar q).domain := by
        simpa only [scalar', transportOrdinaryTest_domain] using hu
      simpa only [scalar', transportOrdinaryTest_domain,
        transportOrdinaryTest_real_reference] using
        profile.control.positive_jet_small L q j a ha hle' u hu'
          (le_trans (backstep q) hf) (by rwa [anchors q] at hL)
    · intro q sign band j u v hz hf
      rw [taylorOrder]
      simpa only [scalar', transportOrdinaryTest_value,
        transportOrdinaryTest_real_reference] using
        profile.control.comparison q sign band j u v (rooms q sign band hz)
          ((backstep q).trans hf)
  · intro M
    exact (profile.scalar_taylor M).restrict id
      (fun q => transportOrdinaryTest_value jetOrder (profile.scalar q))
      (fun q => transportOrdinaryTest_real_reference jetOrder (profile.scalar q))
      rooms le_rfl
  · obtain ⟨D, hD⟩ := profile.scalar_deriv
    exact ⟨D, fun q sign j z hz hf => by
      simpa only [scalar', transportOrdinaryTest_value] using
        hD q sign j z (rooms q sign j hz) ((backstep q).trans hf)⟩

  · obtain ⟨D, hD, hbound⟩ := profile.scalar_complex_jets
    refine ⟨D, hD, ?_⟩
    intro a ha q sign j z hz hf
    have ha' : a ≤ R.jetOrder + 1 := by simpa only [jetOrder] using ha
    simpa only [scalar', transportOrdinaryTest_value] using
      hbound a ha' q sign j z (rooms q sign j hz) ((backstep q).trans hf)

end Hilbert16.Blueprint
