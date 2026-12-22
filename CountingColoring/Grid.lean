module

public import CountingColoring.Grid.Part0
public import CountingColoring.Grid.Part1
public import CountingColoring.Grid.Part2
public import CountingColoring.Grid.Part3
public import CountingColoring.Grid.Part4

@[expose] public section
namespace CountingColoring.Boxes
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem cube : Cover 0 N 0 N 0 N 0 N :=
  (.sz
  (.sa cell0_0 (.sp cell1_0 (.sy cell2_0 cell3_0)))
  (.sa (.sp cell4_0 cell4_1) (.sp cell0_1 (.sy
  (.sa (.sp (.sy
  (.sa cell1_1 (.sp cell3_1 (.sy cell1_2 cell3_2))) (.sz cell1_3
  (.sa cell0_2 (.sp cell0_3 (.sy
  (.sa cell1_4 (.sp cell2_1 cell0_4)) (.sz
  (.sa cell4_2 cell3_3) cell2_2)))))) (.sy
  (.sa cell1_5 (.sp (.sy cell4_3 (.sz cell1_6
  (.sa cell3_4 (.sp (.sy cell4_4 cell0_5) (.sy cell1_7 (.sz cell2_3 cell4_5)))))) (.sy cell2_4 (.sz cell3_5
  (.sa cell1_8 (.sp cell3_6 cell0_6)))))) (.sz
  (.sa cell2_5 cell2_6)
  (.sa (.sp
  (.sa cell4_6 (.sp cell1_9 cell0_7))
  (.sa cell4_7 (.sp cell1_10 cell4_8))) (.sp (.sy
  (.sa (.sp cell3_7 (.sz cell0_8 cell2_7)) (.sp (.sz (.sy cell4_9 cell0_9) (.sy cell3_8
  (.sa cell1_11 cell4_10))) (.sz (.sy cell2_8
  (.sa cell1_12 cell0_10)) (.sy
  (.sa cell1_13 cell3_9)
  (.sa cell4_11 (.sp cell2_9 cell1_14)))))) (.sz
  (.sa (.sp cell0_11 (.sy cell2_10 cell4_12)) (.sp (.sy
  (.sa cell3_10 cell1_15) (.sz cell3_11
  (.sa cell0_12 cell2_11))) (.sy
  (.sa cell3_12 cell4_13) (.sz cell1_16
  (.sa cell0_13 (.sp cell1_17 cell2_12))))))
  (.sa (.sp cell3_13 (.sy cell0_14 (.sz cell4_14 cell1_18))) (.sp (.sy
  (.sa cell2_13 cell3_14) (.sz
  (.sa cell1_19 cell2_14) cell0_15)) (.sy
  (.sa cell1_20 (.sp cell4_15 cell0_16)) (.sz
  (.sa (.sp cell3_15 cell2_15) (.sp cell4_16 (.sy cell3_16 cell1_21))) cell2_16)))))) (.sy
  (.sa (.sp cell0_17 cell3_17) (.sp (.sz cell1_22 (.sy cell4_17
  (.sa cell3_18 cell2_17))) cell0_18)) (.sz
  (.sa (.sp (.sy cell3_19 cell4_18) cell1_23) (.sp (.sy cell1_24 (.sz cell3_20
  (.sa cell2_18 cell3_21))) cell0_19))
  (.sa (.sp (.sy cell4_19 (.sz cell0_20 cell2_19)) cell3_22) (.sp (.sy
  (.sa cell1_25 (.sp cell2_20 cell4_20)) (.sz
  (.sa cell0_21 (.sp cell3_23 cell4_21)) cell1_26)) (.sy cell2_21 cell4_22)))))))))) (.sp (.sy
  (.sa (.sp cell0_22 (.sy cell2_22 (.sz cell3_24
  (.sa (.sp cell1_27 (.sy cell0_23 (.sz cell3_25 cell1_28))) (.sp cell4_23 (.sy cell2_23 (.sz cell0_24
  (.sa cell3_26 cell1_29)))))))) (.sp cell0_25 (.sy cell4_24 (.sz cell3_27
  (.sa (.sp cell2_24 (.sy cell3_28 (.sz cell4_25
  (.sa cell0_26 cell4_26)))) (.sp cell1_30 cell2_25)))))) (.sz
  (.sa cell3_29 cell1_31)
  (.sa (.sp cell0_27 (.sy
  (.sa (.sp cell4_27 (.sz (.sy cell1_32 cell0_28) (.sy cell3_30 cell2_26))) (.sp cell4_28 (.sz (.sy cell1_33 cell0_29) (.sy
  (.sa cell3_31 (.sp cell4_29 cell2_27))
  (.sa cell1_34 cell4_30))))) (.sz
  (.sa (.sp cell0_30 (.sy cell0_31 cell2_28)) (.sp cell3_32 (.sy cell1_35 cell3_33)))
  (.sa (.sp cell4_31 (.sy cell0_32 cell4_32)) (.sp cell2_29 (.sy (.sz cell2_30 cell3_34) cell1_36)))))) (.sp cell4_33 (.sy (.sz
  (.sa (.sp cell3_35 (.sy cell0_33 cell3_36)) cell2_31)
  (.sa (.sp cell4_34 (.sy
  (.sa (.sp cell1_37 cell0_34) cell1_38) (.sz cell3_37 cell2_32))) (.sp cell4_35 (.sy
  (.sa cell0_35 cell4_36) cell2_33)))) (.sz
  (.sa cell1_39 cell3_38)
  (.sa (.sp cell4_37 (.sy cell0_36 cell4_38)) cell3_39))))))) (.sy
  (.sa (.sp (.sy
  (.sa cell2_34 cell4_39) (.sz cell1_40
  (.sa (.sp (.sy
  (.sa cell0_37 cell4_40) (.sz cell3_40
  (.sa cell1_41 (.sp cell2_35 cell0_38)))) (.sy
  (.sa cell2_36 cell4_41) (.sz cell1_42
  (.sa cell3_41 (.sp cell0_39 cell2_37))))) (.sp (.sy
  (.sa cell4_42 cell1_43) (.sz cell0_40
  (.sa (.sp cell2_38 cell3_42) (.sp cell4_43 cell1_44)))) (.sy
  (.sa cell2_39 cell0_41) (.sz cell3_43
  (.sa (.sp cell4_44 cell0_42) (.sp cell1_45 cell2_40)))))))) (.sy cell3_44 (.sz cell2_41
  (.sa (.sp (.sy cell0_43 (.sz cell4_45 cell2_42)) cell1_46) (.sp (.sy cell3_45 (.sz cell4_46 cell0_44)) cell3_46))))) (.sp (.sy cell4_47 (.sz cell1_47
  (.sa (.sp (.sy cell1_48 (.sz cell3_47
  (.sa (.sp cell4_48 cell2_43) cell3_48))) (.sy cell0_45 (.sz cell1_49
  (.sa cell4_49 cell2_44)))) (.sp cell1_50 cell0_46)))) (.sy cell2_45 (.sz cell3_49 cell3_50)))) (.sz
  (.sa (.sp cell2_46 cell4_50) cell0_47)
  (.sa (.sp (.sy
  (.sa (.sp (.sz (.sy
  (.sa cell4_51 cell0_48)
  (.sa cell1_51 cell4_52)) (.sy
  (.sa (.sp cell2_47 cell3_51) (.sp cell1_52 (.sz cell0_49 cell2_48)))
  (.sa (.sp cell3_52 cell2_49) (.sp cell4_53 (.sz cell0_50 cell1_53))))) (.sz (.sy
  (.sa cell3_53 cell1_54)
  (.sa cell4_54 cell2_50)) (.sy
  (.sa (.sp cell3_54 cell0_51) (.sp (.sz cell1_55 cell4_55) cell2_51))
  (.sa (.sp (.sz cell0_52 cell3_55) cell4_56) (.sp (.sz cell1_56 cell3_56) (.sz cell0_53 cell2_52)))))) (.sp (.sz (.sy
  (.sa cell3_57 cell2_53)
  (.sa cell1_57 cell4_57)) (.sy
  (.sa (.sp cell0_54 (.sz cell3_58 cell2_54)) (.sp (.sz cell4_58 cell1_58) (.sz cell0_55 cell2_55)))
  (.sa (.sp cell3_59 (.sz cell4_59 cell1_59)) (.sp cell2_56 (.sz cell1_60 cell0_56))))) (.sz (.sy
  (.sa cell4_60 cell3_60)
  (.sa cell0_57 cell1_61)) (.sy
  (.sa (.sp (.sz cell3_61 cell2_57) cell4_61) (.sp (.sz cell0_58 cell1_62) cell2_58))
  (.sa (.sp (.sz cell3_62 cell1_63) cell0_59) (.sp (.sz cell4_62 cell2_59) cell1_64)))))) (.sz
  (.sa (.sp (.sy (.sz cell3_63
  (.sa cell4_63 cell2_60)) (.sz cell3_64
  (.sa cell0_60 cell3_65))) (.sy (.sz cell1_65
  (.sa (.sp cell4_64 cell1_66) cell2_61)) (.sz cell0_61
  (.sa (.sp cell4_65 cell1_67) (.sp cell3_66 cell0_62))))) (.sp (.sy (.sz cell2_62
  (.sa cell1_68 cell0_63)) (.sz cell4_66
  (.sa cell3_67 cell2_63))) (.sy (.sz cell4_67
  (.sa cell4_68 cell0_64)) (.sz cell2_64
  (.sa cell1_69 cell2_65)))))
  (.sa (.sp (.sy (.sz
  (.sa (.sp cell3_68 cell0_65) (.sp cell4_69 cell2_66)) cell3_69) (.sz
  (.sa (.sp cell1_70 cell4_70) (.sp cell0_66 cell1_71)) cell2_67)) (.sy (.sz
  (.sa (.sp (.sy cell0_67 cell3_70) cell4_71) (.sp (.sy cell0_68 cell1_72) cell3_71))
  (.sa cell2_68 cell0_69)) (.sz
  (.sa (.sp (.sy cell4_72 cell1_73) (.sy cell2_69 cell3_72)) (.sp (.sy cell4_73 cell1_74) (.sy cell0_70 cell2_70)))
  (.sa cell3_73 cell4_74)))) (.sp (.sy (.sz
  (.sa (.sp cell0_71 cell2_71) (.sp cell1_75 cell3_74))
  (.sa cell1_76 cell0_72)) (.sz
  (.sa (.sp cell4_75 cell2_72) cell0_73) cell1_77)) (.sy (.sz
  (.sa (.sp cell3_75 cell4_76) (.sp cell2_73 cell4_77))
  (.sa cell1_78 cell0_74)) (.sz
  (.sa (.sp cell3_76 cell2_74) (.sp cell4_78 cell0_75))
  (.sa cell1_79 cell3_77))))))) (.sy
  (.sa (.sp (.sz (.sy cell4_79 cell2_75) (.sy
  (.sa cell0_76 cell4_80)
  (.sa (.sp cell3_78 cell1_80) (.sp cell2_76 cell0_77)))) cell1_81) (.sp (.sz cell3_79 (.sy
  (.sa cell0_78 cell4_81)
  (.sa cell2_77 cell3_80))) cell4_82)) (.sz
  (.sa (.sp (.sy cell1_82 (.sz cell0_79
  (.sa cell0_80 cell2_78))) cell4_83) cell3_81)
  (.sa (.sp (.sy (.sz
  (.sa cell4_84 cell0_81)
  (.sa cell2_79 cell1_83)) (.sz
  (.sa (.sp cell2_80 cell1_84) (.sp cell3_82 cell0_82))
  (.sa cell4_85 cell1_85))) (.sy cell0_83 cell4_86)) (.sp (.sy (.sz cell2_81 cell3_83) (.sz
  (.sa cell1_86 cell0_84) cell4_87)) cell0_85))))) (.sp (.sy (.sz
  (.sa (.sp (.sy cell3_84 cell1_87) cell2_82) cell4_88)
  (.sa (.sp (.sy
  (.sa (.sp cell0_86 cell3_85) (.sp cell1_88 cell2_83)) (.sz
  (.sa cell4_89 cell0_87)
  (.sa cell3_86 cell1_89))) (.sy
  (.sa (.sp cell2_84 cell4_90) cell0_88) (.sz
  (.sa cell1_90 cell3_87)
  (.sa cell2_85 cell4_91)))) (.sp (.sy
  (.sa cell3_88 cell1_91) (.sz cell0_89 cell4_92)) (.sy cell2_86 cell1_92)))) (.sz
  (.sa (.sp (.sy cell0_90 cell3_89) cell4_93) cell2_87)
  (.sa (.sp (.sy (.sz
  (.sa cell3_90 cell1_93) cell0_91) (.sz
  (.sa cell2_88 cell4_94) cell1_94)) (.sy (.sz
  (.sa cell4_95 cell3_91) cell2_89) (.sz cell1_95 cell0_92))) (.sp (.sy cell3_92 cell4_96) cell2_90)))) (.sy (.sz cell0_93
  (.sa (.sp (.sy cell4_97 cell3_93) cell1_96) cell0_94)) (.sz cell1_97
  (.sa (.sp (.sy cell4_98 cell2_91) cell1_98) cell3_94))))))))) (.sz
  (.sa (.sp (.sy cell0_95 cell1_99) (.sy
  (.sa cell4_99 cell3_95) cell2_92)) (.sp (.sy cell4_100 cell0_96) cell1_100))
  (.sa (.sp (.sy
  (.sa cell2_93 (.sp cell0_97 (.sz (.sy
  (.sa cell3_96 cell0_98) cell4_101) (.sy cell2_94 cell1_101)))) (.sz
  (.sa cell3_97 (.sp cell3_98 (.sy cell3_99 cell2_95))) cell0_99)) (.sy
  (.sa (.sp (.sz
  (.sa cell1_102 (.sp cell4_102 (.sy cell2_96 (.sz cell1_103
  (.sa cell3_100 cell1_104)))))
  (.sa cell0_100 (.sp cell4_103 (.sy cell3_101 cell2_97)))) (.sz
  (.sa cell0_101 (.sp (.sy cell4_104 cell0_102) cell3_102))
  (.sa cell3_103 (.sp (.sy cell1_105 (.sz
  (.sa cell2_98 cell3_104) cell4_105)) cell2_99)))) (.sp (.sz (.sy
  (.sa (.sp (.sz cell4_106 (.sy cell0_103 cell1_106)) (.sz cell4_107 (.sy
  (.sa cell0_104 cell2_100)
  (.sa cell3_105 (.sp cell1_107 cell0_105))))) (.sp (.sz cell4_108 (.sy
  (.sa cell3_106 cell1_108)
  (.sa cell2_101 cell4_109))) (.sz cell0_106 (.sy
  (.sa (.sp cell3_107 cell2_102) (.sp (.sz cell1_109 cell3_108) (.sz cell0_107 cell1_110)))
  (.sa (.sp cell4_110 (.sz cell0_108 cell2_103)) (.sp (.sz cell3_109 cell1_111) (.sz cell0_109 (.sy cell4_111 cell3_110))))))))
  (.sa (.sp (.sz cell0_110 (.sy cell2_104 cell4_112)) (.sz (.sy cell1_112 cell3_111) (.sy
  (.sa cell0_111 (.sp cell2_105 (.sz cell1_113 cell4_113)))
  (.sa (.sp cell3_112 cell1_114) (.sp cell0_112 (.sz cell3_113 (.sy cell2_106 cell4_114))))))) (.sp (.sz cell2_107 (.sy
  (.sa cell3_114 cell1_115)
  (.sa cell0_113 cell4_115))) (.sz (.sy cell2_108 cell3_115) (.sy
  (.sa (.sp (.sz cell0_114 cell4_116) (.sz cell1_116 (.sy cell0_115 cell2_109))) (.sp (.sz cell3_116 cell1_117) (.sz cell4_117 (.sy cell0_116 cell3_117))))
  (.sa (.sp (.sz cell2_110 cell4_118) (.sz cell1_118 (.sy cell2_111 cell0_117))) (.sp (.sz cell3_118 cell4_119) (.sz cell3_119 (.sy cell1_119 cell2_112))))))))) (.sy
  (.sa (.sp cell0_118 (.sz (.sy
  (.sa cell4_120 cell3_120)
  (.sa cell4_121 (.sp cell1_120 cell2_113))) cell0_119)) (.sp (.sz (.sy
  (.sa cell1_121 cell4_122)
  (.sa cell3_121 cell0_120)) cell2_114) (.sz (.sy
  (.sa (.sp cell1_122 cell3_122) (.sp (.sz cell2_115 cell4_123) (.sz cell0_121 cell1_123)))
  (.sa (.sp cell4_124 (.sz cell3_123 cell2_116)) (.sp (.sz cell1_124 cell0_122) (.sz (.sy cell2_117 cell4_125) cell0_123)))) (.sy cell3_124 cell1_125))))
  (.sa (.sp cell2_118 (.sz (.sy
  (.sa cell4_126 (.sp cell0_124 cell3_125))
  (.sa cell2_119 (.sp cell1_126 cell0_125))) cell4_127)) (.sp (.sz (.sy cell1_127 cell4_128) cell2_120) (.sz (.sy
  (.sa (.sp cell3_126 (.sz (.sy cell2_121 cell0_126) cell4_129)) (.sp cell1_128 (.sz (.sy cell2_122 cell4_130) cell3_127)))
  (.sa (.sp cell0_127 (.sz (.sy cell3_128 cell2_123) cell0_128)) (.sp cell4_131 (.sz (.sy cell1_129 cell0_129) cell3_129)))) cell2_124))))) (.sz (.sy
  (.sa (.sp (.sz cell4_132 (.sy
  (.sa cell1_130 cell3_130)
  (.sa cell0_130 (.sp cell4_133 cell1_131)))) cell2_125) (.sp (.sz cell2_126 (.sy
  (.sa (.sp cell1_132 cell0_131) (.sp cell3_131 cell2_127))
  (.sa (.sp (.sz cell4_134 cell0_132) cell2_128) (.sp (.sz cell4_135 cell1_133) cell3_132)))) cell4_136))
  (.sa (.sp (.sz cell4_137 (.sy
  (.sa cell2_129 (.sp (.sz cell4_138 cell0_133) cell3_133))
  (.sa (.sp (.sz cell4_139 cell1_134) cell3_134) (.sp (.sz cell4_140 (.sy cell3_135 cell2_130)) cell4_141)))) cell4_142) (.sp (.sz cell4_143 (.sy
  (.sa (.sp (.sz cell0_134 (.sy cell4_144 cell1_135)) cell3_136) (.sp (.sz cell0_135 (.sy cell2_131 cell3_137)) cell4_145))
  (.sa (.sp (.sz cell0_136 (.sy
  (.sa cell4_146 cell1_136)
  (.sa cell0_137 cell2_132))) cell3_138) (.sp (.sz cell4_147 (.sy cell1_137
  (.sa cell3_139 cell4_148))) cell0_138)))) cell2_133))) (.sy
  (.sa (.sp (.sz (.sy
  (.sa cell2_134 cell0_139)
  (.sa cell4_149 (.sp cell3_140 cell2_135))) cell1_138) (.sz cell4_150 cell0_140)) (.sp (.sz (.sy
  (.sa (.sp cell2_136 cell3_141) (.sp (.sz cell1_139 cell0_141) cell4_151))
  (.sa (.sp (.sz cell3_142 cell2_137) (.sz cell0_142 cell1_140)) (.sp (.sz (.sy cell2_138 cell1_141) cell4_152) (.sz cell0_143 cell3_143)))) (.sy cell2_139
  (.sa cell4_153 cell1_142))) (.sz (.sy cell3_144 cell0_144) cell4_154)))
  (.sa (.sp (.sz (.sy
  (.sa (.sp cell1_143 cell3_145) (.sp (.sz cell2_140 cell0_145) (.sz cell1_144 cell0_146)))
  (.sa (.sp cell3_146 cell4_155) (.sp (.sz (.sy cell0_147 cell2_141) cell1_145) (.sz cell4_156 cell3_147)))) cell0_148) (.sz cell1_146 cell2_142)) (.sp (.sz (.sy
  (.sa (.sp (.sz (.sy cell3_148 cell1_147) cell4_157) (.sz cell2_143 cell0_149)) (.sp (.sz (.sy cell3_149 cell4_158) cell0_150) (.sz cell1_148 cell3_150)))
  (.sa (.sp (.sz (.sy cell2_144
  (.sa cell0_151 cell4_159)) cell3_151) (.sz (.sy cell1_149 cell0_152) cell2_145)) (.sp (.sz (.sy cell4_160
  (.sa cell3_152 cell1_150)) cell0_153) (.sz (.sy cell2_146 cell3_153) cell1_151)))) (.sy cell4_161 cell2_147)) (.sz (.sy cell0_154 cell3_154) cell1_152))))))) (.sz
  (.sa (.sp
  (.sa cell0_155 (.sp (.sy cell3_155 cell2_148) (.sy (.sz cell4_162
  (.sa cell3_156 (.sp cell1_153 cell4_163))) (.sz cell0_156
  (.sa cell2_149 (.sp cell0_157 cell3_157))))))
  (.sa cell1_154 (.sp (.sy cell2_150 cell1_155) cell0_158))) (.sp (.sy
  (.sa (.sp (.sz cell0_159 (.sy cell4_164 cell1_156)) (.sz cell3_158 (.sy
  (.sa (.sp cell0_160 (.sz cell2_151 cell4_165)) (.sp cell1_157 (.sz cell0_161 (.sy cell2_152 cell3_159))))
  (.sa (.sp cell4_166 (.sz cell1_158 cell0_162)) (.sp cell2_153 (.sz cell3_160 (.sy cell4_167 cell1_159))))))) (.sp (.sz cell3_161 (.sy
  (.sa cell2_154 cell0_163) cell4_168)) (.sz (.sy cell1_160 cell2_155) (.sy
  (.sa (.sp (.sz cell0_164 cell3_162) (.sz (.sy cell1_161 cell4_169) (.sy
  (.sa cell2_156 cell0_165)
  (.sa cell1_162 cell3_163)))) (.sp (.sz cell4_170 cell2_157) (.sz cell0_166 (.sy cell4_171 cell1_163))))
  (.sa (.sp (.sz cell3_164 cell2_158) (.sz cell3_165 (.sy
  (.sa cell0_167 cell2_159) cell1_164))) (.sp cell4_172 (.sz cell0_168 (.sy cell2_160 cell3_166)))))))) (.sz
  (.sa cell0_169 cell4_173)
  (.sa (.sp cell1_165 (.sy
  (.sa (.sp cell3_167 (.sz cell2_161 cell2_162)) (.sp cell3_168 (.sz cell0_170 (.sy cell4_174 cell1_166)))) (.sz cell0_171
  (.sa cell1_167 cell3_169)))) (.sp cell2_163 (.sy (.sz
  (.sa cell4_175 cell0_172)
  (.sa (.sp cell1_168 (.sy cell2_164 cell4_176)) (.sp cell3_170 cell1_169))) (.sz cell0_173
  (.sa cell3_171 cell4_177))))))) (.sy
  (.sa (.sp (.sz cell2_165 (.sy
  (.sa (.sp (.sz cell2_166
  (.sa cell0_174 cell2_167)) cell1_170) (.sp (.sz cell1_171 (.sy cell3_172 cell4_178)) cell1_172))
  (.sa cell0_175 (.sp (.sz cell1_173 (.sy cell1_174 cell2_168)) cell0_176)))) cell0_177) (.sp (.sz cell0_178 (.sy
  (.sa (.sp (.sz cell0_179 (.sy
  (.sa cell1_175 cell2_169)
  (.sa cell4_179 cell3_173))) cell0_180) (.sp (.sz cell0_181 (.sy
  (.sa cell0_182 cell4_180) cell3_174)) cell1_176))
  (.sa (.sp (.sz cell2_170 (.sy cell2_171 cell1_177)) cell0_183) (.sp (.sz cell0_184 (.sy cell0_185 cell4_181)) cell1_178)))) cell1_179)) (.sz cell1_180
  (.sa (.sp (.sy
  (.sa cell1_181 cell3_175) cell4_182) cell2_172) (.sp (.sy (.sz cell2_173
  (.sa cell2_174 cell0_186)) cell1_182) cell4_183))))))
  (.sa (.sp
  (.sa cell4_184 (.sp cell1_183 (.sy cell0_187 cell4_185)))
  (.sa cell3_176 (.sp (.sy (.sz
  (.sa cell1_184 (.sp cell2_175 cell1_185)) cell4_186) (.sz
  (.sa cell0_188 cell3_177) cell2_176)) cell4_187))) (.sp (.sy
  (.sa (.sp cell2_177 (.sz (.sy
  (.sa cell0_189 (.sp cell1_186 cell1_187))
  (.sa cell4_188 cell2_178)) cell3_178)) (.sp (.sz cell0_190 cell3_179) (.sz (.sy
  (.sa (.sp cell4_189 (.sz (.sy cell3_180 cell1_188) cell2_179)) (.sp cell4_190 (.sz (.sy cell0_191 cell2_180) cell3_181)))
  (.sa (.sp cell1_189 cell4_191) (.sp cell3_182 cell1_190))) cell0_192))) (.sz
  (.sa (.sp cell2_181 (.sy
  (.sa cell3_183 cell2_182) cell0_193)) (.sp cell3_184 (.sy (.sz
  (.sa cell4_192 cell1_191) cell2_183) cell3_185))) cell0_194)) (.sy
  (.sa (.sp (.sz (.sy
  (.sa (.sp (.sz cell4_193 cell0_195) cell1_192) (.sp (.sz (.sy cell2_184 cell0_196) cell3_186) (.sz cell3_187 cell1_193)))
  (.sa (.sp (.sz cell4_194 cell2_185) cell0_197) (.sp (.sz (.sy cell2_186 cell1_194) cell3_188) (.sz cell0_198 cell4_195)))) cell3_189) (.sz cell2_187 cell1_195)) (.sp (.sz (.sy
  (.sa (.sp (.sz (.sy
  (.sa cell4_196 cell0_199)
  (.sa cell2_188 cell3_190)) cell1_196) (.sz (.sy cell4_197 cell2_189) cell0_200)) (.sp (.sz (.sy
  (.sa cell3_191 cell1_197)
  (.sa cell2_190 cell4_198)) cell0_201) (.sz (.sy cell1_198 cell3_192) cell4_199)))
  (.sa (.sp (.sz (.sy
  (.sa cell0_202 cell2_191) cell1_199) cell3_193) (.sz cell4_200 cell0_203)) (.sp (.sz (.sy cell3_194 cell2_192) cell0_204) (.sz cell1_200 cell4_201)))) (.sy cell2_193 cell0_205)) (.sz cell3_195 cell4_202))) (.sz
  (.sa (.sp (.sy
  (.sa (.sp cell1_201 cell0_206) (.sp (.sz (.sy cell2_194 cell3_196) cell0_207) cell4_203)) (.sz
  (.sa cell0_208 cell3_197) cell1_202)) cell2_195) (.sp (.sy (.sz
  (.sa (.sp (.sy cell2_196 cell0_209) cell4_204) (.sp cell3_198 cell1_203))
  (.sa cell4_205 cell1_204)) (.sz
  (.sa cell0_210 cell2_197) cell1_205)) cell4_206))
  (.sa cell2_198 cell3_199)))))))) (.sp (.sy (.sz
  (.sa (.sp cell4_207 (.sy
  (.sa (.sp cell0_211 cell4_208) cell0_212)
  (.sa cell1_206 cell2_199))) (.sp cell3_200 (.sy cell3_201 cell0_213)))
  (.sa (.sp cell1_207 (.sy
  (.sa cell4_209 cell2_200)
  (.sa cell1_208 cell0_214))) (.sp cell3_202 (.sy cell4_210 cell1_209)))) (.sz
  (.sa cell2_201 cell3_203)
  (.sa cell0_215 cell3_204))) (.sy (.sz
  (.sa (.sp (.sy
  (.sa (.sp (.sz cell1_210 (.sy
  (.sa (.sp cell3_205 cell4_211) (.sp cell0_216 cell2_202))
  (.sa (.sp cell3_206 cell1_211) cell0_217))) (.sz cell3_207 (.sy
  (.sa (.sp (.sz cell4_212 cell2_203) (.sz cell4_213 cell1_212)) (.sp cell3_208 cell4_214))
  (.sa (.sp (.sz cell0_218 cell2_204) (.sz cell0_219 cell1_213)) (.sp cell4_215 cell3_209))))) (.sp (.sz cell0_220 (.sy
  (.sa cell2_205 cell0_221) cell3_210)) (.sz cell1_214 (.sy
  (.sa cell4_216 cell0_222)
  (.sa cell1_215 cell2_206)))))
  (.sa (.sp (.sz cell0_223 (.sy
  (.sa cell2_207 cell3_211)
  (.sa cell4_217 cell0_224))) (.sz cell1_216 (.sy
  (.sa (.sp (.sz cell0_225 cell2_208) (.sz cell3_212 (.sy cell4_218 cell1_217))) (.sp cell0_226 cell3_213))
  (.sa (.sp cell4_219 (.sz cell1_218 (.sy cell2_209 cell0_227))) (.sp cell1_219 cell3_214))))) (.sp (.sz cell2_210 (.sy cell4_220 cell2_211)) (.sz cell0_228 (.sy
  (.sa cell1_220 cell0_229) cell3_215))))) (.sy
  (.sa (.sp (.sz cell2_212 (.sy
  (.sa cell0_230 cell2_213)
  (.sa (.sp cell4_221 cell1_221) cell3_216))) cell1_222) cell1_223)
  (.sa (.sp (.sz cell2_214 (.sy
  (.sa (.sp (.sz cell2_215 cell0_231) cell4_222) cell2_216)
  (.sa (.sp (.sz cell4_223 cell3_217) cell4_224) cell4_225))) cell2_217) cell2_218))) (.sp (.sy
  (.sa (.sp cell1_224 cell0_232) cell4_226) cell3_218) cell0_233))
  (.sa (.sp (.sy
  (.sa (.sp (.sz (.sy
  (.sa (.sp cell4_227 cell1_225) (.sp cell2_219 cell4_228))
  (.sa cell2_220 cell0_234)) cell1_226) (.sz (.sy
  (.sa (.sp (.sz cell3_219 cell4_229) (.sz cell2_221 cell0_235)) (.sp (.sz cell1_227 cell4_230) (.sz cell3_220 cell0_236)))
  (.sa (.sp (.sz cell2_222 cell4_231) (.sz (.sy cell1_228 cell3_221) cell0_237)) (.sp (.sz cell4_232 cell1_229) (.sz cell2_223 cell3_222)))) (.sy
  (.sa cell0_238 cell4_233)
  (.sa cell1_230 cell3_223)))) (.sp (.sz (.sy
  (.sa (.sp cell2_224 cell1_231) cell0_239)
  (.sa cell4_234 cell2_225)) cell3_224) (.sz (.sy
  (.sa (.sp cell2_226 cell1_232) (.sp cell0_240 cell4_235))
  (.sa (.sp cell3_225 cell4_236) cell0_241)) (.sy
  (.sa cell2_227 cell1_233) cell3_226))))
  (.sa (.sp (.sz (.sy
  (.sa cell1_234 cell4_237) cell2_228) cell0_242) (.sz (.sy
  (.sa (.sp cell0_243 (.sz (.sy cell3_227 cell4_238) cell1_235)) (.sp cell2_229 (.sz cell3_228 cell1_236)))
  (.sa (.sp cell4_239 (.sz (.sy cell0_244 cell2_230) cell1_237)) (.sp cell3_229 cell4_240))) (.sy cell2_231 cell1_238))) (.sp (.sz cell0_245 cell3_230) (.sz (.sy
  (.sa (.sp cell1_239 cell3_231) cell2_232)
  (.sa cell4_241 cell1_240)) cell0_246)))) (.sy
  (.sa (.sp (.sz (.sy
  (.sa (.sp (.sz cell3_232 cell2_233) cell1_241) (.sp cell4_242 cell0_247))
  (.sa (.sp (.sz cell2_234 cell3_233) cell1_242) (.sp cell0_248 cell4_243))) (.sy
  (.sa cell3_234 cell2_235)
  (.sa cell1_243 cell4_244))) (.sz cell3_235 cell0_249)) (.sp (.sz (.sy
  (.sa cell2_236 cell4_245)
  (.sa cell1_244 cell0_250)) (.sy cell4_246 cell3_236)) cell2_237))
  (.sa (.sp (.sz (.sy
  (.sa (.sp (.sz (.sy cell0_251 cell1_245) cell3_237) (.sz cell4_247 cell0_252)) (.sp cell2_238 cell1_246))
  (.sa (.sp (.sz (.sy cell0_253 cell3_238) cell4_248) (.sz cell2_239 cell1_247)) (.sp cell4_249 cell3_239))) (.sy
  (.sa cell0_254 cell1_248) cell2_240)) (.sz cell0_255 cell3_240)) (.sp (.sz (.sy
  (.sa cell4_250 cell1_249)
  (.sa cell1_250 cell2_241)) cell0_256) cell3_241)))) (.sp (.sy
  (.sa (.sp (.sz (.sy cell2_242 cell4_251) cell3_242) (.sz (.sy cell1_251 cell4_252) cell0_257)) (.sp cell2_243 cell3_243)) (.sz
  (.sa (.sp cell4_253 cell1_252) cell2_244) cell4_254)) (.sy
  (.sa (.sp (.sz cell0_258 cell3_244) cell2_245) cell1_253) (.sz cell0_259 cell2_246))))) (.sz
  (.sa (.sp (.sy (.sz
  (.sa cell3_245 cell4_255)
  (.sa (.sp (.sy cell1_254 cell4_256) (.sy
  (.sa (.sp cell0_260 (.sz cell2_247 cell3_246)) (.sp cell4_257 cell2_248)) (.sz cell1_255
  (.sa cell4_258 cell0_261)))) (.sp cell2_249 (.sy cell3_247 cell0_262)))) (.sz cell1_256
  (.sa (.sp cell2_250 (.sy (.sz cell4_259 cell0_263) cell3_248)) cell1_257))) (.sy (.sz cell2_251
  (.sa (.sp (.sy
  (.sa cell2_252 cell4_260) cell3_249) cell1_258) cell1_259)) cell4_261)) (.sp cell0_264 cell2_253))
  (.sa (.sp (.sy (.sz
  (.sa (.sp cell1_260 (.sy
  (.sa (.sp cell2_254 cell4_262) cell3_250) (.sz cell2_255 cell0_265))) (.sp cell1_261 (.sy cell0_266 cell4_263)))
  (.sa cell1_262 cell3_251)) (.sz
  (.sa (.sp cell4_264 (.sy cell2_256 cell4_265)) cell0_267) cell3_252)) (.sy (.sz
  (.sa (.sp (.sy
  (.sa (.sp (.sz (.sy cell1_263 cell4_266) cell3_253) cell0_268) (.sp cell2_257 cell3_254)) (.sz
  (.sa (.sp cell4_267 cell1_264) cell1_265)
  (.sa cell3_255 cell2_258))) cell0_269) (.sp (.sy cell4_268 cell1_266) cell2_259))
  (.sa (.sp (.sy cell0_270 cell2_260) cell3_256) cell1_267)) (.sz
  (.sa (.sp (.sy (.sz cell2_261 cell0_271) cell4_269) cell3_257) cell3_258)
  (.sa cell1_268 cell0_272)))) (.sp (.sy (.sz cell2_262 cell4_270) cell3_259) (.sy cell0_273 cell1_269))))))))))))

end CountingColoring.Boxes
