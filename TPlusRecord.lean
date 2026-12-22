namespace TPlusRecord

inductive Formula : Type where
  | mem    : Nat → Nat → Formula
  | eq     : Nat → Nat → Formula
  | memU   : Nat → Nat → Formula
  | neg    : Formula → Formula
  | imp    : Formula → Formula → Formula
  | forall : Nat → Formula → Formula
  deriving Repr, DecidableEq

def cantorPair (a b : Nat) : Nat :=
  ((a + b) * (a + b + 1)) / 2 + b

def cantorUnpair (z : Nat) : Nat × Nat :=
  let w := (Nat.sqrt (8 * z + 1) - 1) / 2
  let t := (w * w + w) / 2
  let b := z - t
  let a := w - b
  (a, b)

theorem cantorUnpair_snd_le (z : Nat) : (cantorUnpair z).2 ≤ z := by
  dsimp [cantorUnpair]
  exact Nat.sub_le z _
theorem cantorUnpair_fst_le (z : Nat) : (cantorUnpair z).1 ≤ z := by
  dsimp [cantorUnpair]
  have hsqrt : Nat.sqrt (8 * z + 1) * Nat.sqrt (8 * z + 1) ≤ 8 * z + 1 :=
    Nat.sqrt_le (8 * z + 1)
  have hpos : 1 ≤ Nat.sqrt (8 * z + 1) := by
    have hlt : 8 * z + 1 < (Nat.sqrt (8 * z + 1) + 1) * (Nat.sqrt (8 * z + 1) + 1) :=
      Nat.lt_succ_sqrt (8 * z + 1)
    rcases Nat.eq_zero_or_pos (Nat.sqrt (8 * z + 1)) with hz | hp
    · rw [hz] at hlt; simp at hlt
    · exact hp
  have hw2 : ((Nat.sqrt (8 * z + 1) - 1) / 2) * 2 ≤ Nat.sqrt (8 * z + 1) - 1 :=
    Nat.div_mul_le_self _ 2
  generalize (Nat.sqrt (8 * z + 1) - 1) / 2 = k at hw2 ⊢
  have h2w1 : 2 * k + 1 ≤ Nat.sqrt (8 * z + 1) := by
    omega
  have hsq2 : (2 * k + 1) * (2 * k + 1) ≤ 8 * z + 1 :=
    Nat.le_trans (Nat.mul_self_le_mul_self h2w1) hsqrt
  have hexpand : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
    have h4 : 2 * k * (2 * k) = 4 * (k * k) := by
      calc 2 * k * (2 * k)
        _ = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
        _ = 2 * (2 * (k * k)) := by rw [Nat.mul_left_comm k 2 k]
        _ = 4 * (k * k) := by rw [← Nat.mul_assoc 2 2 (k * k)]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h4]
    omega
  rw [hexpand] at hsq2
  have hk_sq : k ≤ k * k := Nat.le_mul_self k
  have hk4 : 4 * k ≤ 4 * (k * k) := Nat.mul_le_mul_left 4 hk_sq
  have h8k : 8 * k + 1 ≤ 8 * z + 1 := by
    calc 8 * k + 1
      _ = 4 * k + 4 * k + 1 := by rw [← Nat.add_mul 4 4 k]
      _ ≤ 4 * (k * k) + 4 * k + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right hk4 (4 * k)) 1
      _ ≤ 8 * z + 1 := hsq2
  have hk_le_z : k ≤ z :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_succ_le_succ h8k) (by decide)
  exact Nat.le_trans (Nat.sub_le k _) hk_le_z

-- end of cantorUnpair_fst_le
def decodeFormula : Nat → Formula
  | 0 => Formula.mem 0 0
  | n + 1 =>
    let m := n + 1
    let tag := m % 6
    let payload := m / 6
    match tag with
    | 0 =>
      let p := cantorUnpair payload
      Formula.mem p.1 p.2
    | 1 =>
      let p := cantorUnpair payload
      Formula.eq p.1 p.2
    | 2 =>
      let p := cantorUnpair payload
      Formula.memU p.1 p.2
    | 3 =>
      Formula.neg (decodeFormula payload)
    | 4 =>
      let p := cantorUnpair payload
      Formula.imp (decodeFormula p.1) (decodeFormula p.2)
    | _ =>
      let p := cantorUnpair payload
      Formula.forall p.1 (decodeFormula p.2)
termination_by n => n
decreasing_by
  all_goals
    simp_wf
    have hdiv : (n + 1) / 6 < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide)
  · exact hdiv
  · exact Nat.lt_of_le_of_lt (cantorUnpair_fst_le _) hdiv
  · exact Nat.lt_of_le_of_lt (cantorUnpair_snd_le _) hdiv
  · exact Nat.lt_of_le_of_lt (cantorUnpair_snd_le _) hdiv

def fOr (φ ψ : Formula) : Formula := .imp (.neg φ) ψ
def fAnd (φ ψ : Formula) : Formula := .neg (.imp φ (.neg ψ))
def fIff (φ ψ : Formula) : Formula := fAnd (.imp φ ψ) (.imp ψ φ)
def fExists (k : Nat) (φ : Formula) : Formula := .neg (.forall k (.neg φ))

inductive OrdTerm : Type where
  | zero : OrdTerm
  | psi  : Nat → OrdTerm → OrdTerm
  | add  : OrdTerm → OrdTerm → OrdTerm
  deriving Repr, DecidableEq

def ordLt : OrdTerm → OrdTerm → Bool
  | .zero, .zero => false
  | .zero, _     => true
  | _, .zero     => false
  | .psi v1 a1, .psi v2 a2 =>
      if v1 != v2 then v1 < v2 else ordLt a1 a2
  | .psi v1 a1, .add b1 _ =>
      ordLt (.psi v1 a1) b1
  | .add a1 _, .psi v2 a2 =>
      if a1 == .psi v2 a2 then false else ordLt a1 (.psi v2 a2)
  | .add a1 b1, .add a2 b2 =>
      if a1 != a2 then ordLt a1 a2 else ordLt b1 b2

def coeffBounded (v : Nat) : OrdTerm → Bool
  | .zero => true
  | .psi v' a =>
      if v' < v then true
      else coeffBounded v a
  | .add a b => coeffBounded v a && coeffBounded v b

def isNormalForm : OrdTerm → Bool
  | .zero => true
  | .psi v a => isNormalForm a && coeffBounded v a
  | .add a b =>
      match a with
      | .add _ _ => false
      | _ => isNormalForm a && isNormalForm b &&
             match b with
             | .add b1 _ => !ordLt a b1
             | _ => !ordLt a b


def rawDecodeOrd : Nat → OrdTerm
  | 0 => OrdTerm.zero
  | n + 1 =>
      let tag := (n + 1) % 3
      let payload := (n + 1) / 3
      match tag with
      | 0 => OrdTerm.zero
      | 1 =>
          let p := cantorUnpair payload
          OrdTerm.psi p.1 (rawDecodeOrd p.2)
      | _ =>
          let p := cantorUnpair payload
          OrdTerm.add (rawDecodeOrd p.1) (rawDecodeOrd p.2)
termination_by n => n
decreasing_by
  all_goals
    simp_wf
    have hdiv : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide)
  · exact Nat.lt_of_le_of_lt (cantorUnpair_snd_le _) hdiv
  · exact Nat.lt_of_le_of_lt (cantorUnpair_fst_le _) hdiv
  · exact Nat.lt_of_le_of_lt (cantorUnpair_snd_le _) hdiv

def decodeOrd (n : Nat) : OrdTerm :=
  if isNormalForm (rawDecodeOrd n) then rawDecodeOrd n else OrdTerm.zero

theorem decodeOrd_isNormalForm (n : Nat) : isNormalForm (decodeOrd n) = true := by
  unfold decodeOrd
  split
  · assumption
  · rfl

structure TPlusModel where
  Carrier : Type
  memRel  : Carrier → Carrier → Prop
  univRel : OrdTerm → Carrier → Prop
  embedNat : Nat → Carrier
  embedNat_inj : ∀ m k, embedNat m = embedNat k → m = k

def satisfiesInUniverse (M : TPlusModel) (α : OrdTerm)
    (env : Nat → M.Carrier) : Formula → Prop
  | .mem j k      => M.memRel (env j) (env k)
  | .eq j k       => env j = env k
  | .memU j _     => M.univRel α (env j)
  | .neg φ        => ¬ satisfiesInUniverse M α env φ
  | .imp φ ψ      => satisfiesInUniverse M α env φ → satisfiesInUniverse M α env ψ
  | .forall k φ   => ∀ x : M.Carrier, M.univRel α x →
                       satisfiesInUniverse M α (fun v => if v = k then x else env v) φ

def axExtensionality : Formula :=
  .forall 0 (.forall 1 (.imp
    (.forall 2 (fIff (.mem 2 0) (.mem 2 1)))
    (.eq 0 1)))

def axFoundation : Formula :=
  .forall 0 (.imp
    (fExists 1 (.mem 1 0))
    (fExists 1 (fAnd (.mem 1 0) (.neg (fExists 2 (fAnd (.mem 2 1) (.mem 2 0)))))))

def axPairing : Formula :=
  .forall 0 (.forall 1 (fExists 2 (fAnd (.mem 0 2) (.mem 1 2))))

def axUnion : Formula :=
  .forall 0 (fExists 1 (.forall 2 (.forall 3
    (.imp (fAnd (.mem 3 2) (.mem 2 0)) (.mem 3 1)))))

def axPowerSet : Formula :=
  .forall 0 (fExists 1 (.forall 2
    (.imp (.forall 3 (.imp (.mem 3 2) (.mem 3 0))) (.mem 2 1))))

def axInfinity : Formula :=
  fExists 0 (fAnd
    (fExists 1 (fAnd (.mem 1 0) (.forall 2 (.neg (.mem 2 1)))))
    (.forall 1 (.imp (.mem 1 0)
      (fExists 2 (fAnd (.mem 2 0) (.forall 3 (fIff (.mem 3 2) (fOr (.mem 3 1) (.eq 3 1)))))))))

structure IsModelOfTPlus (M : TPlusModel) : Prop where
  univ_transitive : ∀ α x y, M.univRel α y → M.memRel x y → M.univRel α x
  univ_cumulative : ∀ α β x, ordLt α β = true → M.univRel α x → M.univRel β x
  zfc_core : ∀ α (env : Nat → M.Carrier),
    satisfiesInUniverse M α env axExtensionality ∧
    satisfiesInUniverse M α env axFoundation ∧
    satisfiesInUniverse M α env axPairing ∧
    satisfiesInUniverse M α env axUnion ∧
    satisfiesInUniverse M α env axPowerSet ∧
    satisfiesInUniverse M α env axInfinity
  reflection_schema : ∀ α (φ : Formula) (env : Nat → M.Carrier),
    satisfiesInUniverse M α env φ →
    ∃ β, ordLt β α = true ∧ satisfiesInUniverse M β env φ
  large_cardinal_I0 : ∃ (j : M.Carrier → M.Carrier),
    (∀ x y, M.memRel x y ↔ M.memRel (j x) (j y)) ∧
    (∃ crit, j crit ≠ crit)
  embeds_LNGN_in_U0 : ∀ (P_lngn m : Nat),
    ∃ (P_tplus : Nat),
      P_tplus ≤ P_lngn + 6 ∧
      ∀ (env : Nat → M.Carrier), satisfiesInUniverse M OrdTerm.zero
        (fun v => if v = 0 then M.embedNat m else env v)
        (decodeFormula P_tplus)


def uniquelyDefines (M : TPlusModel) (i P m : Nat) : Prop :=
  let α := decodeOrd i
  let φ := decodeFormula P
  let baseEnv := fun _ => M.embedNat 0
  let testEnv (k : Nat) := fun v => if v = 0 then M.embedNat k else baseEnv v
  satisfiesInUniverse M α (testEnv m) φ ∧
  ∀ k : Nat, k ≠ m → ¬ satisfiesInUniverse M α (testEnv k) φ

theorem uniquelyDefines_unique (M : TPlusModel) (i P m1 m2 : Nat)
    (h1 : uniquelyDefines M i P m1) (h2 : uniquelyDefines M i P m2) :
    m1 = m2 := by
  exact Classical.byContradiction fun hne => h1.2 m2 (Ne.symm hne) h2.1

noncomputable section
open Classical

noncomputable def witnessValue (M : TPlusModel) (i P : Nat) : Nat :=
  if h : ∃ m : Nat, uniquelyDefines M i P m then
    Classical.choose h
  else
    0

theorem witnessValue_eq_of_uniquelyDefines (M : TPlusModel) (i P m : Nat)
    (h : uniquelyDefines M i P m) :
    witnessValue M i P = m := by
  unfold witnessValue
  have hex : ∃ k : Nat, uniquelyDefines M i P k := ⟨m, h⟩
  simp only [hex, ↓reduceDIte]
  exact uniquelyDefines_unique M i P (Classical.choose hex) m (Classical.choose_spec hex) h

noncomputable def sumOverFormulas (M : TPlusModel) (i : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => sumOverFormulas M i p + witnessValue M i p

noncomputable def gAux (M : TPlusModel) (n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => gAux M n i + sumOverFormulas M i n

noncomputable def g (M : TPlusModel) (n : Nat) : Nat :=
  gAux M n n

noncomputable def iterG (M : TPlusModel) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => g M (iterG M k x)

def upArrow : Nat → Nat → Nat → Nat
  | a, 0, b => a * b
  | _, _ + 1, 0 => 1
  | a, c + 1, b + 1 => upArrow a c (upArrow a (c + 1) b)

noncomputable def N_TPlus (M : TPlusModel) : Nat :=
  iterG M 10 (upArrow 10 10 10)

theorem sumOverFormulas_mono (M : TPlusModel) (i : Nat) :
    ∀ b1 b2, b1 ≤ b2 → sumOverFormulas M i b1 ≤ sumOverFormulas M i b2
  | b1, 0, h => by
      have hb : b1 = 0 := Nat.eq_zero_of_le_zero h
      subst hb; exact Nat.le_refl 0
  | b1, b2 + 1, h => by
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Nat.le_refl _
      · have hle : b1 ≤ b2 := Nat.lt_succ_iff.mp hlt
        have ih := sumOverFormulas_mono M i b1 b2 hle
        exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem witnessValue_le_sumOverFormulas (M : TPlusModel) (i P bound : Nat)
    (hP : P < bound) :
    witnessValue M i P ≤ sumOverFormulas M i bound := by
  have h1 : witnessValue M i P ≤ sumOverFormulas M i (P + 1) :=
    Nat.le_add_left _ _
  exact Nat.le_trans h1 (sumOverFormulas_mono M i (P + 1) bound hP)

theorem gAux_mono_idx (M : TPlusModel) (n : Nat) :
    ∀ k1 k2, k1 ≤ k2 → gAux M n k1 ≤ gAux M n k2
  | k1, 0, h => by
      have hk : k1 = 0 := Nat.eq_zero_of_le_zero h
      subst hk; exact Nat.le_refl 0
  | k1, k2 + 1, h => by
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Nat.le_refl _
      · have hle : k1 ≤ k2 := Nat.lt_succ_iff.mp hlt
        have ih := gAux_mono_idx M n k1 k2 hle
        exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem uniquelyDefined_in_U0_le_g (M : TPlusModel) (n P m : Nat)
    (hn : 0 < n) (hP : P < n) (hdef : uniquelyDefines M 0 P m) :
    m ≤ g M n := by
  have hw : witnessValue M 0 P = m := witnessValue_eq_of_uniquelyDefines M 0 P m hdef
  rw [← hw]
  unfold g
  have h1 : witnessValue M 0 P ≤ sumOverFormulas M 0 n :=
    witnessValue_le_sumOverFormulas M 0 P n hP
  have h2 : sumOverFormulas M 0 n = gAux M n 1 := by
    simp [gAux]
  rw [h2] at h1
  exact Nat.le_trans h1 (gAux_mono_idx M n 1 n hn)

theorem TPlus_captures_LNGN_step (M : TPlusModel) (x P_tplus m : Nat)
    (hcode : P_tplus ≤ x + 6)
    (hdef : uniquelyDefines M 0 P_tplus m) :
    m ≤ g M (x + 7) := by
  have hn : 0 < x + 7 := Nat.zero_lt_succ (x + 6)
  have hP : P_tplus < x + 7 := Nat.lt_succ_of_le hcode
  exact uniquelyDefined_in_U0_le_g M (x + 7) P_tplus m hn hP hdef

end/-! ## 7. Explicit LNGN Language Translation & Embedding Theorem -/

/-- First-order language of LNGN (ZFC + ε₀-indexed universe relation ∈_L) -/
inductive LNGNFormula : Type where
  | mem    : Nat → Nat → LNGNFormula              -- v_j ∈ v_k
  | eq     : Nat → Nat → LNGNFormula              -- v_j = v_k
  | memL   : Nat → Nat → LNGNFormula              -- v_j ∈_L v_k
  | neg    : LNGNFormula → LNGNFormula            -- ¬ φ
  | imp    : LNGNFormula → LNGNFormula → LNGNFormula
  | forall : Nat → LNGNFormula → LNGNFormula
  deriving Repr, DecidableEq

/-- Canonical Gödel encoding of Formula into Nat -/
def encodeFormula : Formula → Nat
  | .mem j k    => 6 * cantorPair j k + 0
  | .eq j k     => 6 * cantorPair j k + 1
  | .memU j k   => 6 * cantorPair j k + 2
  | .neg φ      => 6 * encodeFormula φ + 3
  | .imp φ ψ    => 6 * cantorPair (encodeFormula φ) (encodeFormula ψ) + 4
  | .forall k φ => 6 * cantorPair k (encodeFormula φ) + 5

/-- Faithful syntactic translation from LNGNFormula into L+ -/
def translateLNGN : LNGNFormula → Formula
  | .mem j k    => .mem j k
  | .eq j k     => .eq j k
  | .memL j k   => .memU j k
  | .neg φ      => .neg (translateLNGN φ)
  | .imp φ ψ    => .imp (translateLNGN φ) (translateLNGN ψ)
  | .forall k φ => .forall k (translateLNGN φ)

/-- Semantics of an LNGN model embedded inside U(0) of M -/
def satisfiesLNGN (M : TPlusModel) (env : Nat → M.Carrier) : LNGNFormula → Prop
  | .mem j k    => M.memRel (env j) (env k)
  | .eq j k     => env j = env k
  | .memL j _   => M.univRel OrdTerm.zero (env j)
  | .neg φ      => ¬ satisfiesLNGN M env φ
  | .imp φ ψ    => satisfiesLNGN M env φ → satisfiesLNGN M env ψ
  | .forall k φ => ∀ x : M.Carrier, M.univRel OrdTerm.zero x →
                     satisfiesLNGN M (fun v => if v = k then x else env v) φ

/-- Semantic Faithfulness Theorem: Every LNGN formula holds in the LNGN submodel
    if and only if its translation holds in U(0) of T+. -/
theorem translateLNGN_faithful (M : TPlusModel) (φ : LNGNFormula) :
    ∀ (env : Nat → M.Carrier),
      satisfiesLNGN M env φ ↔ satisfiesInUniverse M OrdTerm.zero env (translateLNGN φ) := by
  induction φ with
  | mem j k =>
      intro env; exact Iff.rfl
  | eq j k =>
      intro env; exact Iff.rfl
  | memL j k =>
      intro env; exact Iff.rfl
  | neg ψ ih =>
      intro env
      simp only [satisfiesLNGN, translateLNGN, satisfiesInUniverse]
      exact not_congr (ih env)
  | imp ψ1 ψ2 ih1 ih2 =>
      intro env
      simp only [satisfiesLNGN, translateLNGN, satisfiesInUniverse]
      exact imp_congr (ih1 env) (ih2 env)
  | forall k ψ ih =>
      intro env
      simp only [satisfiesLNGN, translateLNGN, satisfiesInUniverse]
      constructor
      · intro h x hx
        exact (ih (fun v => if v = k then x else env v)).mp (h x hx)
      · intro h x hx
        exact (ih (fun v => if v = k then x else env v)).mpr (h x hx)

/-- Uniqueness Preservation Theorem: If φ uniquely defines m in LNGN, then
    translateLNGN φ uniquely defines m inside U(0) of T+. -/
theorem translateLNGN_preserves_unique_def (M : TPlusModel) (φ : LNGNFormula) (m : Nat)
    (h_sat : satisfiesLNGN M (fun v => if v = 0 then M.embedNat m else M.embedNat 0) φ)
    (h_uniq : ∀ k : Nat, k ≠ m →
      ¬ satisfiesLNGN M (fun v => if v = 0 then M.embedNat k else M.embedNat 0) φ) :
    satisfiesInUniverse M OrdTerm.zero
      (fun v => if v = 0 then M.embedNat m else M.embedNat 0) (translateLNGN φ) ∧
    ∀ k : Nat, k ≠ m →
      ¬ satisfiesInUniverse M OrdTerm.zero
          (fun v => if v = 0 then M.embedNat k else M.embedNat 0) (translateLNGN φ) := by
  refine ⟨(translateLNGN_faithful M φ _).mp h_sat, ?_⟩
  intro k hk hcontra
  exact h_uniq k hk ((translateLNGN_faithful M φ _).mpr hcontra)

-- end of Section 7
end TPlusRecord
