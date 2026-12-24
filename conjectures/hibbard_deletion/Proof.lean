import conjectures.hibbard_deletion.Final

theorem result : Claim := by
  refine ⟨1 / 10000, 12400000, by norm_num, by norm_num, ?_⟩
  rintro join (rfl | rfl) n T hn hT
  · exact ⟨HD.lower BinaryTree.keys_hibbardJoin BinaryTree.blind_hibbardJoin HD.walks_hibbard hn hT,
      HD.upper BinaryTree.keys_hibbardJoin BinaryTree.blind_hibbardJoin HD.walks_hibbard
        HD.adds_hibbard hn hT⟩
  · exact ⟨HD.lower BinaryTree.keys_textbookJoin BinaryTree.blind_textbookJoin HD.walks_textbook
        hn hT,
      HD.upper BinaryTree.keys_textbookJoin BinaryTree.blind_textbookJoin HD.walks_textbook
        HD.adds_textbook hn hT⟩
