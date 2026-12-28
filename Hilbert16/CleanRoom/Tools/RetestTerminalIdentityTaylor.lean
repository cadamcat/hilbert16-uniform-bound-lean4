import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.JointUnknownJets
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionZero
import Hilbert16.CleanRoom.Tools.RetestTerminalFormulaLaw
import Hilbert16.CleanRoom.Tools.RetestTerminalZeroTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact extraction at the last band with zero implicit increments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {s : Fin (m+1)} {U : LaterTailAtlas Tag F (n+q) (Fin.append b u) s}
  {j : Fin m} {a : ℝ} {sign : Bool}

/-- The selected last-band leaf has the expected earlier zero prefix
and its stated owning exponent. -/
theorem terminalExponent_zeroPrefix (last : owningTailStart j = Fin.last m) (a : ℝ) :
    (PacketLabel.child j 0 a).terminalExponent last = Function.update (0 : Space m) j a := by
  funext l
  by_cases eq : l = j
  · subst l
    rw [Function.update_self]
    change (Fin.snoc (0 : Space j.val) a : Space (j.val+1)) _ = a
    have read : (⟨j.val, Nat.lt_succ_self _⟩ : Fin (j.val+1)) = Fin.last j.val := Fin.ext rfl
    exact (congrArg (Fin.snoc (0 : Space j.val) a : Space (j.val+1)) read).trans (Fin.snoc_last _ _)
  · have below : l.val < j.val := by
      have size := congrArg Fin.val last
      change j.val+1 = m at size
      have ne : l.val ≠ j.val := fun h => eq (Fin.ext h)
      omega
    rw [Function.update_of_ne eq]
    change (Fin.snoc (0 : Space j.val) a : Space (j.val+1)) _ = 0
    have read : (⟨l.val, Nat.lt_succ_of_lt below⟩ : Fin (j.val+1)) = (⟨l.val,below⟩ : Fin j.val).castSucc := Fin.ext rfl
    exact (congrArg (Fin.snoc (0 : Space j.val) a : Space (j.val+1)) read).trans (Fin.snoc_castSucc _ _ _)

/-- The original earlier zero-prefix child is a valid tail label. -/
theorem zeroPrefix_child_later (startEq : s = j.castSucc) (v : ℝ) :
    IsLaterTailLabel s (PacketLabel.child j 0 v) := by
  subst s
  refine ⟨by change j.val ≤ j.val+1; omega,?_⟩
  intro l hl
  change l.val < j.val at hl
  let r : Fin j.val := ⟨l.val,hl⟩
  have same : l = r.castSucc := Fin.ext rfl
  rw [same]
  simp [PacketLabel.child]

/-- Once every positive equation seed has zero terminal germ, the
actual final-band finite Taylor formula extracts the original ordinary
coefficient at the requested exponent. All nonempty correction words
have zero weight, even if they occur in the full syntactic fiber. -/
theorem RawTaylorCoefficientTail.terminal_identity_of_zeroSeeds
    (K : RawTaylorCoefficientTail S U j 0 a) (last : owningTailStart j = Fin.last m)
    (startEq : s = j.castSucc) (request : PacketRequest m (n+q) k (Fin.append b u))
    (sign : Bool)
    (zero : ∀ v ∈ fullOwningSeedValues P sign j, ∀ i,
      ((P.equation i).tree.array sign).coeff (exponentOfCoordinates m
        ((PacketLabel.child j 0 v).terminalExponent last)) = 0) :
    (K.atlas.tree.array sign).coeff 0 =
      (U.tree.array sign).coeff (exponentOfCoordinates m ((PacketLabel.child j 0 a).terminalExponent last)) := by
  let α := (PacketLabel.child j 0 a : PacketLabel m)
  let ν := α.terminalExponent last
  let f := U.coefficient sign ν
  let I := OwningRawTaylorIndex P U.coefficientFamily sign j 0 a
  have nearCorrection := eventually_all.mpr (fun p : I => eventually_all.mpr (fun t : Fin p.val.2.length =>
    eventually_all.mpr (fun i : Fin q => liftedOwningCoefficient_zeroNear_terminalSeeds (P := P) (sign := sign) last
      (ofLex (p.val.2.get t)).1 i zero)))
  have domain : ∀ᶠ t in 𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ)), t ∈ f.domain := f.domain_open.mem_nhds f.contains_germ
  have leafEq : PacketLabel.leaf m ν = α := α.leaf_terminalExponent last
  have prefixEq : PacketLabel.takePrefix ν j = 0 := by
    change PacketLabel.takePrefix ((PacketLabel.child j 0 a).terminalExponent last) j = 0
    rw [terminalExponent_zeroPrefix last]
    funext l
    have ne : (⟨l.val,lt_trans l.isLt j.isLt⟩ : Fin m) ≠ j := fun eq => (Nat.ne_of_lt l.isLt) (congrArg Fin.val eq)
    exact Function.update_of_ne ne _ _
  have value : ν j = a := by
    change (PacketLabel.child j 0 a).terminalExponent last j = a
    rw [terminalExponent_zeroPrefix last,Function.update_self]
  by_cases present : a ∈ U.tree.children sign j 0
  · apply Subtype.ext
    rw [← f.coefficient_germ]
    apply K.data.terminal_formula S.contextData request last j rfl sign f.value (f.analytic _ f.contains_germ)
    filter_upwards [nearCorrection,domain] with t corrections ht r x hx proj
    let oldrep : RepresentativeAt (K.atlas.raw sign ⟨owningTailStart j,0⟩)
        ((K.atlas.raw sign ⟨owningTailStart j,0⟩).tag r) x := ⟨r,hx,rfl⟩
    obtain ⟨fixed,read,_⟩ := (K.toFixed sign).sample oldrep
    rw [show (K.atlas.raw sign ⟨owningTailStart j,0⟩).value r x = fixed.value from read]
    change fixed.representative.value x = f.value t
    let p₀ : I := ⟨(owningExponent a,[]), (mem_rawOwningTaylorFiber U.tree (fullOwningSeeds P sign j) sign j 0 a _).mpr
      ⟨present,by simp,by simp⟩⟩
    have other (p : I) (ne : p ≠ p₀) : fixed.representative.weight p x = 0 := by
      have nonempty : p.val.2 ≠ [] := by
        intro nil
        apply ne
        apply Subtype.ext
        apply Prod.ext
        · have read := (mem_rawOwningTaylorFiber U.tree (fullOwningSeeds P sign j) sign j 0 a p.val).mp p.property
          simpa only [nil,List.sum_nil,add_zero] using read.2.2
        · exact nil
      let i₀ : Fin p.val.2.length := ⟨0,List.length_pos_iff.mpr nonempty⟩
      unfold OwningRawTaylorRepresentative.weight
      apply Finset.sum_eq_zero
      intro color _
      have vanish : (liftedOwningCoefficient P sign j (ofLex (p.val.2.get i₀)).1 (color i₀)).value
          (fixed.representative.increment p i₀ (color i₀)) x = 0 :=
        corrections p i₀ (color i₀) _ x (((fixed.representative.mem_domain x).mp fixed.contains p).2 i₀ (color i₀)) proj
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) vanish,mul_zero]
    unfold OwningRawTaylorRepresentative.value
    rw [Finset.sum_eq_single p₀ (fun p _ hn => other p hn) (fun h => False.elim (h (Finset.mem_univ _)))]
    have rawDomain := ((fixed.representative.mem_domain x).mp fixed.contains p₀).1
    have readLeaf := U.terminal_identity sign ν
    rw [leafEq] at readLeaf
    -- The empty derivative and empty correction word have unit weight.
    have weight : fixed.representative.weight p₀ x = (U.raw sign α).value (fixed.representative.raw p₀) x := by
      simp [OwningRawTaylorRepresentative.weight,p₀,originalUnknownJet,jointUnknownWirtingerJet,ordinaryGraphInput_pair]
      rfl
    rw [weight]
    exact (readLeaf (fixed.representative.raw p₀) x (zeroPrefix_child_later startEq a) rawDomain (proj.symm ▸ ht)).trans (congrArg f.value proj)
  · have absent : (U.tree.array sign).coeff (exponentOfCoordinates m ν) = 0 := by
      apply U.tree.absent_leaf sign ν j
      rwa [prefixEq,value]
    rw [absent]
    apply Subtype.ext
    apply K.data.terminal_formula S.contextData request last j rfl sign (fun _ => 0) analyticAt_const
    filter_upwards [nearCorrection] with t corrections r x hx proj
    let oldrep : RepresentativeAt (K.atlas.raw sign ⟨owningTailStart j,0⟩)
        ((K.atlas.raw sign ⟨owningTailStart j,0⟩).tag r) x := ⟨r,hx,rfl⟩
    obtain ⟨fixed,read,_⟩ := (K.toFixed sign).sample oldrep
    rw [show (K.atlas.raw sign ⟨owningTailStart j,0⟩).value r x = fixed.value from read]
    change fixed.representative.value x = 0
    unfold OwningRawTaylorRepresentative.value
    apply Finset.sum_eq_zero
    intro p _
    have nonempty : p.val.2 ≠ [] := by
      intro nil
      have read := (mem_rawOwningTaylorFiber U.tree (fullOwningSeeds P sign j) sign j 0 a p.val).mp p.property
      have eq : p.val.1 = owningExponent a := by simpa only [nil,List.sum_nil,add_zero] using read.2.2
      have child := read.1
      rw [eq] at child
      exact present child
    let i₀ : Fin p.val.2.length := ⟨0,List.length_pos_iff.mpr nonempty⟩
    unfold OwningRawTaylorRepresentative.weight
    apply Finset.sum_eq_zero
    intro color _
    have vanish : (liftedOwningCoefficient P sign j (ofLex (p.val.2.get i₀)).1 (color i₀)).value
        (fixed.representative.increment p i₀ (color i₀)) x = 0 :=
      corrections p i₀ (color i₀) _ x (((fixed.representative.mem_domain x).mp fixed.contains p).2 i₀ (color i₀)) proj
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) vanish,mul_zero]

#print axioms terminalExponent_zeroPrefix
#print axioms RawTaylorCoefficientTail.terminal_identity_of_zeroSeeds

end Hilbert16.Blueprint
