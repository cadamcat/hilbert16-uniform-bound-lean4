import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SeamData
import Hilbert16.PackageProofs.FiniteChildIsolation.LeadingBuffer
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildJoinErrors
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Control
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledFamily
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledOpenDomain
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledPacket
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CutoffRegularity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GluedPieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GluedSourceData
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.RaisedBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamJoinSources
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamOverlap
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.UniformPieceSourceData
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.UnitGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.RegularPieces
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
import Hilbert16.PackageProofs.FiniteChildIsolation.StateFacts
/-!
# Coupling on the exact finite child continuation

All band pieces, supported sources, seams and quantitative controls are
assembled on the requested later history, retaining every preceding join.
Source: 03-separation.tex:270–294,321–433,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem exists_recoupling {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) (ε : ℝ) (hε : 0 < ε)
    (hchoice : ChildCollarChoice G a earlier
      (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))) :
    ∃ next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a),
      next.history =
        V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp) := by
  classical
  let h' := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S := V.state h'
  let q : Fin m := ⟨p.val + 1, hp⟩
  let ell' := Function.update ell p a
  have hfacts := childState_facts G a ε hε hp
  have hraw := hfacts.1
  have hzeroth := hfacts.2.2.2.1
  obtain ⟨piece₀, _, _⟩ := exists_regular_pieces (S.evaluation ()) q ell' hraw
  let piece := rootAlignedPieces (S.evaluation ()) ell' piece₀
  obtain ⟨H_P, hgateP, _, K_P, hKP, hpieceData⟩ :=
    exists_uniform_piece_source_data S.bounds q ell' hraw hzeroth
  obtain ⟨H_J, hgateJ, K_J, β, hKJ, hβ, hjoin⟩ := exists_child_piece_join_errors G a earlier hp ε hε hchoice
  obtain ⟨L, rule, hleft, hright, hbound⟩ := Coupling.exists_state_seam_data S q
  obtain ⟨H_Q, hgateQ, hsource⟩ :=
    Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.exists_uniform_seam_join_sources (C := C) S.family L hKJ hβ
  obtain ⟨H_JQ, hgateJQ, hJQJ, hJQQ⟩ := exists_gated_threshold_above S.family hgateJ hgateQ
  obtain ⟨H_star, hgateStar, hstarJQ, hstarP⟩ := exists_gated_threshold_above S.family hgateJQ hgateP
  let B' := raisedBounds S.bounds hgateStar
  have hBstar : ThresholdAbove S.family B'.threshold H_star :=
    fun i u hr e he => hr e (List.mem_append_right _ he)
  have hBJ : ThresholdAbove S.family B'.threshold H_J :=
    thresholdAbove_trans (thresholdAbove_trans hBstar hstarJQ) hJQJ
  have hBQ : ThresholdAbove S.family B'.threshold H_Q :=
    thresholdAbove_trans (thresholdAbove_trans hBstar hstarJQ) hJQQ
  have hBP : ThresholdAbove S.family B'.threshold H_P := thresholdAbove_trans hBstar hstarP
  let c : ℝ := min (S.bounds.sourcePrecision / 2) (min (β / 2) 1)
  let K : ℝ := max K_P (2 * K_J)
  have hc : 0 < c := lt_min (half_pos S.bounds.sourcePrecision_positive)
    (lt_min (half_pos hβ) zero_lt_one)
  have hK : 0 < K := lt_of_lt_of_le hKP (le_max_left _ _)
  have hpacket (sign : Bool) : ∃ Q : CoupledPacket (S.evaluation ()) sign q ell' B'.threshold,
      Q.piece = piece sign ∧ Q.value = seamGlue rule sign (bandPieceJets (piece sign)) ∧
      Q.rate = (fun l => seamGlue rule sign
        (fun j => ((S.family.test ()).geometry.determination sign j).scale l)) ∧
      Q.joinRule = rule sign ∧ Q.joinConstant = K_J ∧ Q.joinPrecision = β ∧
      Q.sourceCount ≤ m * (S.bounds.sourceCount + m * m * S.bounds.sourceCount) + m ∧
      (∀ q, c ≤ (Q.source q).precision ∧ (Q.source q).prefactor ≤ K ∧ c ≤ (Q.source q).costLower) ∧
      ∀ idx z, (Q.source idx).value z ≠ 0 → Q.sourceBand idx < q →
        signedHeight sign z < ((S.family.test ()).geometry.room sign (Q.sourceBand idx)).good z.re +
          ((S.family.test ()).geometry.room sign (Q.sourceBand idx)).collarWidth z.re := by
    have hP (j : Fin m) (hj : j ≤ q) :=
      hpieceData B'.threshold hBP () sign j hj (piece sign j hj)
    let count := fun j hj => (hP j hj).choose
    let source := fun j hj => (hP j hj).choose_spec.choose
    have hPspec := fun j hj => (hP j hj).choose_spec.choose_spec
    have hPwithin j hj q : c ≤ (source j hj q).precision ∧
        (source j hj q).prefactor ≤ K ∧ c ≤ (source j hj q).costLower := by
      have h := (hPspec j hj).2.2.2 q
      exact ⟨(min_le_left _ _).trans h.1,
        h.2.1.trans (le_max_left _ _), (min_le_left _ _).trans h.2.2⟩
    have hQ (j : Fin m) (hj : j < q) :
        ∃ Q : PacketSource (S.evaluation ()) sign
            ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) q.isLt⟩ B'.threshold,
          Q.mechanism = .join j (Nat.lt_succ_self _) ∧
          (∀ z ∈ ((S.family.test ()).geometry.room sign j).collar,
            Q.value z =
              ((piece sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) q.isLt⟩
                  (by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj)).jet [] z -
                (piece sign j hj.le).jet [] z) *
              (fderiv ℝ (rule sign j hj).value z Complex.I -
                Complex.I * fderiv ℝ (rule sign j hj).value z 1)) ∧
          Q.costLower = 1 ∧ Q.precision = β / 2 ∧ Q.prefactor = 2 * K_J := by
      have hjstep : j.val + 1 < m := by omega
      let next : Fin m := ⟨j.val + 1, hjstep⟩
      have hnext : next ≤ q := by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj
      obtain ⟨Q, hmech, hvalue, _, _, hlower, hprecision, hprefactor⟩ :=
        hsource B'.threshold hBQ () (S.evaluation ()) sign j hjstep (rule sign j hj).value
        ((piece sign j hj.le).jet []) ((piece sign next hnext).jet [])
        (fun z hz _ dir hdir => hbound sign j hj z hz dir hdir)
        (fun z hz hr => hjoin B'.threshold hBJ sign (piece sign) j hj z hz hr)
      exact ⟨Q, hmech, hvalue, hlower, hprecision, hprefactor⟩
    let join := fun j hj => (hQ j hj).choose
    have hQspec := fun j hj => (hQ j hj).choose_spec
    have hQwithin j hj : c ≤ (join j hj).precision ∧
        (join j hj).prefactor ≤ K ∧ c ≤ (join j hj).costLower := by
      change c ≤ (join j hj).precision ∧ (join j hj).prefactor ≤ K ∧ c ≤ (join j hj).costLower
      rw [(hQspec j hj).2.2.2.1, (hQspec j hj).2.2.2.2,
        (hQspec j hj).2.2.1]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), le_max_right _ _,
        (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨total, band, sources, hcount, hband, hsupp, hstop, hexact, hwithin⟩ :=
      exists_glued_source_data sign rule hleft hright (piece sign)
        (fun j hj z hz _ => (B'.coverage () z hz.2).1 sign ⟨j.castSucc, prefixCoefficients ell' j⟩
          (Or.inl ⟨j, prefixCoefficients ell' j, rfl, hraw sign j hj, hz.1⟩))
        count source
        (fun j hj => (hPspec j hj).2.1) (fun j hj => (hPspec j hj).2.2.1)
        join (fun j hj => (hQspec j hj).1) (fun j hj => (hQspec j hj).2.1)
        (fun j hj => (hPspec j hj).1) hPwithin hQwithin
    let packet := packetOfSourceData rule hleft hright hfacts.2.2.2.2.2.2.2.2.1
      (piece sign)
      (fun j hj z hz _ => (B'.coverage () z hz.2).1 sign ⟨j.castSucc, prefixCoefficients ell' j⟩
          (Or.inl ⟨j, prefixCoefficients ell' j, rfl, hraw sign j hj, hz.1⟩))
      K_J β hKJ hβ (fun j hj z hz hw => hjoin B'.threshold hBJ sign (piece sign) j hj z hz hw.2)
      total band hband sources hsupp hstop hexact
    exact ⟨packet, rfl, rfl, rfl, rfl, rfl, rfl, hcount, hwithin, hstop⟩
  let packet : ∀ (i : Unit) (sign : Bool), CoupledPacket (S.evaluation i) sign q ell' B'.threshold :=
    fun _ sign => (hpacket sign).choose
  have hspec sign := (hpacket sign).choose_spec
  let G' := familyOfUniformPackets B' packet
    (m * (S.bounds.sourceCount + m * m * S.bounds.sourceCount) + m) c K hc hK
    (fun _ sign => (hspec sign).2.2.2.2.2.2.1)
    (fun _ sign => (hspec sign).2.2.2.2.2.2.2.1)
    (fun _ sign => by
      change c ≤ ((hpacket sign).choose).joinPrecision
      rw [(hspec sign).2.2.2.2.2.1]
      dsimp [c]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    (fun _ sign => by
      change ((hpacket sign).choose).joinConstant ≤ K
      rw [(hspec sign).2.2.2.2.1]
      exact le_trans (by linarith) (le_max_right K_P (2 * K_J)))
  obtain ⟨far, W, hwidths⟩ := exists_unit_far_geometry G'
  let T := S.family.test ()
  have hdomains : ∀ sign, IsOpen (coupledDomain T.geometry sign q) :=
    fun sign => Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.isOpen_coupledDomain T.geometry sign q
  have hvalue : Set.EqOn (G'.packet () true).value (G'.packet () false).value
      (coupledDomain T.geometry true q ∩ coupledDomain T.geometry false q) := by
    intro z hz
    change ((hpacket true).choose).value z = ((hpacket false).choose).value z
    rw [(hspec true).2.1, (hspec false).2.1]
    have hv := seamGlue_value_overlap rule hleft hright (S.evaluation ()) ell' piece₀ hz
    exact hv
  have hrate : ∀ l, Set.EqOn ((G'.packet () true).rate l) ((G'.packet () false).rate l)
      (coupledDomain T.geometry true q ∩ coupledDomain T.geometry false q) := by
    intro l z hz
    change ((hpacket true).choose).rate l z = ((hpacket false).choose).rate l z
    rw [(hspec true).2.2.1, (hspec false).2.2.1]
    have hv := seamGlue_rate_overlap rule hleft hright (S.evaluation ()) l hz
    exact hv
  have hstrict : ∀ sign idx z, ((G'.packet () sign).source idx).value z ≠ 0 →
      (G'.packet () sign).sourceBand idx < q →
      signedHeight sign z < (T.geometry.room sign ((G'.packet () sign).sourceBand idx)).good z.re +
        (T.geometry.room sign ((G'.packet () sign).sourceBand idx)).collarWidth z.re :=
    fun sign idx z hnz hj => (hspec sign).2.2.2.2.2.2.2.2 idx z hnz hj
  have hjoins := hfacts.2.1
  have hnorm := hfacts.2.2.1
  have hfirst := hfacts.2.2.2.2.1
  have htaylor := hfacts.2.2.2.2.2.1
  have hwindow := hfacts.2.2.2.2.2.2.1
  have hleading := hfacts.2.2.2.2.2.2.2.1
  let control : CoupledQuantitativeControl G' := controlOfData G'
    (far)
    (hraw)
    (hjoins)
    (hnorm)
    (hzeroth)
    (hfirst)
    (S.family.polylogBound)
    (S.family.bufferBound)
    (fun i => by cases i; exact S.family.polylog_bound ())
    (fun i => by cases i; exact S.family.buffer_bound ())
    (T.geometry.sideWeight)
    (fun i => by cases i; exact le_rfl)
    (fun i r child hfree hlt hpos hzero => by
      cases i
      exact Hilbert16.PackageProofs.FiniteChildIsolation.leading_buffer_of_sideWeight F T.geometry
        (hleading.trans T.side_weight_guard) r child hfree hlt hpos hzero)
    (T.geometry.epsilon)
    (T.geometry.epsilon_positive)
    (fun i j => by cases i; rfl)
    (fun i => by
      cases i
      exact ((htaylor (Nat.succ_pos _)).trans (Nat.le_add_left _ _)).trans T.geometry_order)
    (htaylor)
    (W)
    (fun i sign j u hstart hready => by
      cases i
      exact ⟨(hwidths sign j u hstart hready).1, (hwidths sign j u hstart hready).2.1⟩)
    (T.geometry.constant)
    (T.geometry.constant_positive)
    (fun i sign j u hstart hready => by
      cases i
      exact (hwidths sign j u hstart hready).2.2)
    (fun _ i sign j u hu => by
      cases i
      exact T.geometry.collar_width_quarter sign j u hu)
    (hwindow)
    (fun i sign => by cases i; exact hdomains sign)
    (fun i => by cases i; exact hvalue)
    (fun i l _ => by cases i; exact hrate l)
    (fun _ i l _ z hz => by
      cases i
      exact Analytic.root_logarithms_eq (S.evaluation ()) hz.1 hz.2 l)
    (fun i sign q z hq _ hnz => by
      cases i
      exact hstrict sign q z hnz hq)
    (L)
    (fun i sign j hj z hz => by
      cases i
      change ContDiffAt ℝ 1 (((hpacket sign).choose).joinRule j hj).value z
      rw [(hspec sign).2.2.2.1]
      have hjm : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
      exact seamCutoff_contDiffAt T.geometry sign j hjm (rule sign j hj) hz)
    (fun i sign j hj z hz _ direction hdir => by
      cases i
      change logPlusNorm (fderiv ℝ (((hpacket sign).choose).joinRule j hj).value z direction) ≤
        L.value z.re * T.path.joinCost j z.re
      rw [(hspec sign).2.2.2.1]
      exact hbound sign j hj z hz direction hdir)
    (V.clock_expression h')
    (V.gap_expressions h')
    (fun _ => CoupledQuantitativeControl.forward_ready_far_of_finite S.family)
  exact ⟨⟨h', G', control, hfacts.2.2.2.2.2.2.2.2.2⟩, rfl⟩


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
