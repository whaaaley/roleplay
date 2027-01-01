package words

import (
	"encoding/json"
	"os"
	"regexp"
	"strings"
	"testing"
)

// TestGrammar looks for each word of the language in the grammar that colors it, so that none stays plain.
func TestGrammar(t *testing.T) {
	text, err := os.ReadFile("../../grammars/roleplay.tmLanguage.json")
	if err != nil {
		t.Fatal(err)
	}
	if !json.Valid(text) {
		t.Fatal("the grammar is no JSON")
	}
	letters := regexp.MustCompile(`^[A-Za-z]+$`)
	has := map[string]bool{}
	for _, word := range regexp.MustCompile(`[A-Za-z]+`).FindAllString(strings.ReplaceAll(string(text), `\\b`, " "), -1) {
		has[word] = true
	}
	for _, row := range append(Table(), Print()) {
		if letters.MatchString(row.Word) && !has[row.Word] {
			t.Errorf("the grammar doesn't know %s", row.Word)
		}
	}
	for _, sign := range []string{"==", "!=", "<=", ">=", "&&"} {
		if !strings.Contains(string(text), sign) {
			t.Errorf("the grammar doesn't know %s", sign)
		}
	}
}
